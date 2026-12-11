"""Tests for the paper-guide link checker."""
from pathlib import Path
import tempfile
import unittest

import check_paper_links as checker


class LinkErrors(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.root = Path(self.directory.name)
        (self.root / "Entry.lean").write_text("namespace X\n\ntheorem foo : True := trivial\n")

    def tearDown(self):
        self.directory.cleanup()

    def errors(self, markdown):
        document = self.root / "GUIDE.md"
        document.write_text(markdown + "\n\n# A heading\n")
        return checker.link_errors(document)

    def test_correct_anchor(self):
        self.assertEqual(self.errors("[`foo`](Entry.lean#L3)"), [])

    def test_stale_anchor(self):
        self.assertTrue(self.errors("[`foo`](Entry.lean#L1)"))

    def test_missing_file(self):
        self.assertTrue(self.errors("[`foo`](Missing.lean#L3)"))

    def test_heading(self):
        self.assertEqual(self.errors("[here](GUIDE.md#a-heading)"), [])
        self.assertTrue(self.errors("[here](GUIDE.md#no-heading)"))


class Declares(unittest.TestCase):
    def test_qualified_and_kinds(self):
        self.assertTrue(checker.declares("noncomputable def drift (N : CRN σ ι)", "drift"))
        self.assertTrue(checker.declares("structure MIN (S M : Type*) where", "MIN"))
        self.assertTrue(checker.declares("theorem Index.sum_eq [Fintype S]", "sum_eq"))
        self.assertFalse(checker.declares("theorem drift_eq", "drift"))
        self.assertFalse(checker.declares("theorem IsEquilibrium.isNonDeclining", "IsEquilibrium"))


if __name__ == "__main__":
    unittest.main()
