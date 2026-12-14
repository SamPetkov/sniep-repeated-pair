"""Exact symbolic checks for the linear and one-positive-eigenvalue constructions in Section 6."""

import json
import sympy as sp


def main():
    a, b = sp.symbols("a b", real=True)
    # Matrix.charpoly uses an assumption-free polynomial indeterminate.
    t = sp.Symbol("t")
    d = (1 + a + 2 * b) / 4
    p = (1 + a - 2 * b) / 4
    q = (1 - a) / 4
    block = sp.Matrix([[d, p, q, q], [p, d, q, q],
                       [q, q, d, p], [q, q, p, d]])
    char4 = sp.factor(block.charpoly(t).as_expr())
    expected4 = (t - 1) * (t - a) * (t - b) ** 2
    if not (sp.expand(char4 - expected4) == 0):
        raise ValueError('Failed identity: sp.expand(char4 - expected4) == 0')

    cross_squared = (1 + 2 * a) * (-2 * a - b) / 6
    quotient_trace = -2 * a + (1 + 2 * a + b)
    quotient_det = (-2 * a) * (1 + 2 * a + b) - 6 * cross_squared
    if not (sp.simplify(quotient_trace - (1 + b)) == 0):
        raise ValueError('Failed identity: sp.simplify(quotient_trace - (1 + b)) == 0')
    if not (sp.simplify(quotient_det - b) == 0):
        raise ValueError('Failed identity: sp.simplify(quotient_det - b) == 0')
    char5 = sp.expand((t - a) ** 2 * (t - b) *
                      (t ** 2 - quotient_trace * t + quotient_det))
    if not (sp.expand(char5 - (t - 1) * (t - a) ** 2 * (t - b) ** 2) == 0):
        raise ValueError('Failed identity: sp.expand(char5 - (t - 1) * (t - a) ** 2 * (t - b) ** 2) == 0')

    # Independently check the fully assembled five-state matrix, using a free
    # cross entry before imposing the exact radicand relation.
    cross = sp.Symbol("c", real=True)
    trace5 = 1 + 2 * a + 2 * b
    lower_off = (1 + 2 * a) / 2
    full5 = sp.Matrix([
        [0, -a, -a, cross, cross],
        [-a, 0, -a, cross, cross],
        [-a, -a, 0, cross, cross],
        [cross, cross, cross, trace5 / 2, lower_off],
        [cross, cross, cross, lower_off, trace5 / 2],
    ])
    direct_char5 = sp.factor(full5.charpoly(t).as_expr())
    substituted_char5 = sp.expand(direct_char5.subs(cross ** 2, cross_squared))
    if not (sp.expand(substituted_char5 - (t - 1) * (t - a) ** 2 * (t - b) ** 2) == 0):
        raise ValueError('Failed identity: sp.expand(substituted_char5 - (t - 1) * (t - a) ** 2 * (t - b) ** 2) == 0')

    receipt = {
        "method": "exact SymPy polynomial identities; sign domains are proved in Section 6",
        "four_state_characteristic_polynomial": str(char4),
        "negative_region_quotient_trace": str(sp.simplify(quotient_trace)),
        "negative_region_quotient_determinant": str(sp.simplify(quotient_det)),
        "five_state_characteristic_polynomial": str(sp.factor(char5)),
        "direct_five_state_characteristic_before_substitution": str(direct_char5),
        "direct_five_state_characteristic_after_substitution": str(sp.factor(substituted_char5)),
        "all_identity_checks_passed": True,
        "source_note": "paper/main.tex, Section 6",
    }
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
