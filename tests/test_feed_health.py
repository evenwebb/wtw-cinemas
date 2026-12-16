from datetime import date
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import Mock, patch

from cinema_scraper import _validate_published_feeds, extract_films, make_ics_event


class FeedHealthTests(TestCase):
    def test_source_markup_failure_is_distinct_from_empty_listing(self):
        with patch("cinema_scraper.fetch_with_retries") as fetch:
            fetch.return_value = Mock(text="<html>Something changed</html>")
            with self.assertRaisesRegex(ValueError, "No recognizable"):
                extract_films("https://example.com", "Cinema", {})
            fetch.return_value = Mock(text="<html>No films coming soon</html>")
            self.assertEqual(extract_films("https://example.com", "Cinema", {}), [])

    def test_partial_invalid_dated_listing_raises(self):
        html = (
            '<div><div class="filmecatte1"><a href="/film/one/">One</a></div>'
            '<div class="running-time">Expected: 31 February 2027</div></div>'
        )
        with patch("cinema_scraper.fetch_with_retries", return_value=Mock(text=html)):
            with self.assertRaisesRegex(ValueError, "Unparseable release date"):
                extract_films("https://example.com", "Cinema", {})

    def test_feed_accepts_sparse_and_rejects_stale_year(self):
        upcoming = date(2027, 1, 2)
        row = (upcoming, "Film", "Cinema", "https://example.com/film", {}, "cinema")
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            path = out / "wtw-cinema.ics"
            envelope = "BEGIN:VCALENDAR\n{}END:VCALENDAR\n"
            path.write_text(envelope.format(""))
            _validate_published_feeds(out, {"cinema": {}}, [])
            path.write_text(envelope.format(make_ics_event(*row[:-1])))
            _validate_published_feeds(out, {"cinema": {}}, [row])
            path.write_text(path.read_text().replace("20270102", "20260102"))
            with self.assertRaisesRegex(ValueError, "do not match"):
                _validate_published_feeds(out, {"cinema": {}}, [row])
