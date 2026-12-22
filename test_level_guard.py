import unittest
from levels import Level, Spectrum, Columns, simultaneous, regions


class Mixed(unittest.TestCase):
    def test_level_width_and_representation_are_not_interchangeable(self):
        wide, _ = simultaneous(5)
        self.assertIs(type(wide), Columns)
        scalar = next(regions(5))[0]
        old = Spectrum(wide.parts)
        self.assertIs(type(scalar), Level)
        for a in (scalar, old, wide):
            for b in (scalar, old, wide):
                if type(a) is type(b):
                    self.assertEqual(a.join(b), a)
                    self.assertEqual(a.imax(b), b)
                else:
                    with self.assertRaises(ValueError):
                        a.join(b)
                    with self.assertRaises(ValueError):
                        a.imax(b)
        for n, m in ((1, 2), (4, 8)):
            a = simultaneous(n)[0]
            b = simultaneous(m)[0]
            with self.assertRaises(ValueError):
                a.imax(b)
