from datetime import date, datetime
from unittest import TestCase
from unittest.mock import patch

from cinema_scraper import parse_date, parse_uk_date


class DateTests(TestCase):
    def test_release_keeps_published_year(self):
        with patch("cinema_scraper.datetime", wraps=datetime) as clock:
            clock.now.return_value = datetime(2026, 12, 16)
            self.assertEqual(parse_date("Expected: 30 December 2027"), date(2027, 12, 30))
            self.assertEqual(parse_date("Released 1 January 2026"), date(2026, 1, 1))
            self.assertEqual(parse_date("Expected: 1 January 2028"), date(2028, 1, 1))
            self.assertEqual(parse_date("Expected: 1 January"), date(2027, 1, 1))

    def test_showtime_ordinal_abbreviation_and_year(self):
        today = date(2026, 12, 31)
        self.assertEqual(parse_uk_date("Saturday 1st Jan 2028", today), date(2028, 1, 1))
        self.assertEqual(parse_uk_date("Fri 1 Jan", today), date(2027, 1, 1))
        self.assertEqual(parse_uk_date("Tomorrow 1 January", today), date(2027, 1, 1))
        self.assertIsNone(parse_uk_date("29 February 2027", today))
