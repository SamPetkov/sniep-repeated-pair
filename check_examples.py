"""Exact examples for Sections 7 and 8 of Hexagon 2611.00565v1."""

from fractions import Fraction as Q


def check(condition, message):
    if not condition:
        raise ValueError(message)


def criteria(a, b):
    return 1 + 2*a + 2*b, 1 + 4*a*b, 1 + a + 2*b


def cycle(s, xi):
    """Return D^{-1} C_xi D, where D_ii = sqrt(x_{i-1} x_i)."""
    h = Q(1, 2)
    x = (h - xi, h, s + xi, h, h)
    check(min(x) > 0, "diagonal similarity requires positive weights")
    R = [[Q(0)] * 5 for _ in range(5)]
    for i, row in enumerate(R):
        row[(i+1) % 5] = x[(i+1) % 5]
        row[i-1] = x[i-2]
        row[i] = 1 - row[(i+1) % 5] - row[i-1]
        check(min(row) >= 0 and sum(row) == 1, "invalid transition row")

    # Symmetry of D R D^{-1} is equivalent to D^2 R = R^T D^2.
    weights = [x[i-1] * x[i] for i in range(5)]
    for i in range(5):
        for j in range(5):
            check(weights[i] * R[i][j] == weights[j] * R[j][i],
                  "symmetry test failed")
    return R


def trace_powers(R):
    power = R
    for k in range(1, 6):
        yield sum(power[i][i] for i in range(5))
        if k < 5:
            power = [[sum(x*y for x, y in zip(row, col))
                      for col in zip(*R)] for row in power]


def main():
    a, b = Q(1, 3), -Q(3, 4)
    S, curve, line = criteria(a, b)
    check(S > 0 and curve == 0 and line < 0, "point off the open arc")
    expected = [1 + 2*a**k + 2*b**k for k in range(1, 6)]
    diagonals = set()
    for xi in (Q(0), S/8, S/4):
        R = cycle(-a-b, xi)
        check(list(trace_powers(R)) == expected, "power sums disagree")
        diagonal = tuple(sorted(R[i][i] for i in range(5)))
        check(diagonal not in diagonals, "diagonal multisets coincide")
        diagonals.add(diagonal)
        print(f"xi = {xi}: five traces verified, diagonal =",
              ", ".join(map(str, diagonal)))

    values = criteria(Q(2, 5), -Q(71, 100))
    check(values == (Q(19, 50), -Q(17, 125), -Q(1, 50)),
          "Section 8 arithmetic disagrees")
    print("Section 8 criterion values =", ", ".join(map(str, values)))


if __name__ == "__main__":
    main()
