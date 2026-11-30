import argparse
import json
from itertools import combinations
from math import comb
from pathlib import Path


def orientation(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def counts(points):
    size = len(points)
    if size < 3 or len(set(points)) != size:
        raise ValueError("Expected at least three distinct points")

    halving_pairs = []
    edge_counts = [0] * (size // 2)
    smallest_area = None
    for a, b in combinations(range(size), 2):
        sides = [orientation(points[a], points[b], points[c])
                 for c in range(size) if c not in (a, b)]
        if 0 in sides:
            raise ValueError(f"Collinear triple on the line through {a} and {b}")
        area = min(map(abs, sides))
        smallest_area = area if smallest_area is None else min(smallest_area, area)
        left = sum(side > 0 for side in sides)
        edge_counts[min(left, size - 2 - left)] += 1
        if abs(2 * left - (size - 2)) <= 1:
            halving_pairs.append((a, b))

    def intersects(a, b, c, d):
        return (orientation(a, b, c) * orientation(a, b, d) < 0
                and orientation(c, d, a) * orientation(c, d, b) < 0)

    crossings = 0
    for a, b, c, d in combinations(points, 4):
        crossings += (intersects(a, b, c, d) or intersects(a, c, b, d)
                      or intersects(a, d, b, c))

    # In a convex quadrilateral, four of the six pair lines put the other
    # two points on the same side. With an interior point, three lines do.
    crossings_from_edge_counts = sum(
        count * (comb(k, 2) + comb(size - 2 - k, 2))
        for k, count in enumerate(edge_counts)
    ) - 3 * comb(size, 4)
    if crossings != crossings_from_edge_counts:
        raise ArithmeticError("Crossing counts disagree")

    return {
        "points": size,
        "halving_lines": len(halving_pairs),
        "crossings": crossings,
        "minimum_absolute_triangle_determinant": smallest_area,
        "edge_counts_by_smaller_side": edge_counts,
        "halving_pairs_zero_indexed": halving_pairs,
    }


def main():
    parser = argparse.ArgumentParser(description="Verify an integer point configuration exactly")
    parser.add_argument("coordinates", type=Path, nargs="+")
    arguments = parser.parse_args()
    for path in arguments.coordinates:
        points = [tuple(map(int, line.split()))
                  for line in path.read_text(encoding="utf-8-sig").splitlines() if line.strip()]
        if any(len(point) != 2 for point in points):
            raise ValueError(f"Expected exactly two integers per line in {path}")
        print(json.dumps({"file": str(path), **counts(points)}))


if __name__ == "__main__":
    main()
