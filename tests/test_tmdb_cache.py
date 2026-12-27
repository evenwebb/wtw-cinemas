from unittest import TestCase

import cinema_scraper as scraper


class TmdbCacheUpdateTests(TestCase):
    def test_unchanged_entry_keeps_original_timestamp(self):
        cache = {
            "film": {
                "title": "Film",
                "overview": "Plot",
                "cached_at": "2026-12-01T00:00:00+00:00",
            }
        }
        changed = scraper.update_tmdb_cache_entry(
            cache, "film", {"title": "Film", "overview": "Plot"}
        )
        self.assertFalse(changed)
        self.assertEqual(cache["film"]["cached_at"], "2026-12-01T00:00:00+00:00")

    def test_new_and_changed_entries_are_stored_with_fresh_timestamp(self):
        cache = {}
        self.assertTrue(scraper.update_tmdb_cache_entry(cache, "film", {"title": "Film"}))
        self.assertIn("cached_at", cache["film"])
        cache["film"]["cached_at"] = "2026-12-01T00:00:00+00:00"
        self.assertTrue(scraper.update_tmdb_cache_entry(cache, "film", {"title": "Film 2"}))
        self.assertEqual(cache["film"]["title"], "Film 2")
        self.assertNotEqual(cache["film"]["cached_at"], "2026-12-01T00:00:00+00:00")
