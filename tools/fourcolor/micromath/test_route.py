"""Small independent graph oracle for the witness generator."""

from collections import Counter
import itertools
import unittest

import route


class TestRoute(unittest.TestCase):
    def test_exact_threshold(self):
        words = ["".join(w) for w in itertools.product("0123", repeat=5)
                 if all(w[i] != w[i-1] for i in range(5))]
        self.assertEqual(Counter(map(route.pairing, words)),
                         {"01|23": 80, "02|13": 80, "03|12": 80})

        def legal(a, b):
            return all(b[i] not in (a[i], a[(i+1) % 5]) for i in range(5))

        edges = {a: {b for b in words if legal(a, b)} for a in words}
        for a in words:
            reached = {a}
            for _ in range(6):
                reached = set().union(*(edges[w] for w in reached))
            if a == "01012":
                self.assertNotIn("20323", reached)
            reached = set().union(*(edges[w] for w in reached))
            self.assertEqual(len(reached), 80)
            for b in words:
                path = route.route(a, b, 7)
                self.assertEqual(path is not None, b in reached)
                if path:
                    self.assertEqual((len(path), path[0], path[-1]), (8, a, b))
                    self.assertTrue(all(y in edges[x] for x, y in zip(path, path[1:])))

    def test_bounds_and_wrap(self):
        self.assertEqual(len(route.route("01012", "20323", 1000)), 1001)
        with self.assertRaises(ValueError):
            route.route("01012", "20323", 6)
        with self.assertRaises(ValueError):
            route.route("01020", "20323", 7)


if __name__ == "__main__":
    unittest.main()
