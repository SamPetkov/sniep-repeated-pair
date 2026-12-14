"""Exact symbolic checks for the curved constructions in Section 6."""

import json
import sympy as sp


def is_zero_matrix(matrix):
    return all(sp.simplify(entry) == 0 for entry in matrix)


def main():
    x, p, a, t = sp.symbols("x p a t", real=True)
    z = sp.Symbol("z")
    half = sp.Rational(1, 2)
    matrix = sp.Matrix([
        [half - 2*x*x, 2*x*x, half, 0, 0],
        [2*x*x, half - 2*x*x, 0, 0, half],
        [half, 0, 0, x, 0],
        [0, 0, x, 1 - 4*x*x, x],
        [0, half, 0, x, 0],
    ])
    vector = sp.Matrix([2*x, 2*x, 2*x, 1, 2*x])
    norm_squared = (vector.T * vector)[0]
    if not (sp.expand(norm_squared - (1 + 16*x*x)) == 0):
        raise ValueError('Failed identity: sp.expand(norm_squared - (1 + 16*x*x)) == 0')
    if not (is_zero_matrix(matrix * vector - vector)):
        raise ValueError('Failed identity: is_zero_matrix(matrix * vector - vector)')
    quadratic = z*z - (half - 4*x*x)*z - sp.Rational(1, 4)
    char_poly = sp.factor(matrix.charpoly(z).as_expr())
    if not (sp.expand(char_poly - (z-1)*quadratic**2) == 0):
        raise ValueError('Failed identity: sp.expand(char_poly - (z-1)*quadratic**2) == 0')

    projection = vector * vector.T / norm_squared
    complement = sp.eye(5) - projection
    updated = p*matrix + (1-p)*projection
    if not (is_zero_matrix(projection*projection - projection)):
        raise ValueError('Failed identity: is_zero_matrix(projection*projection - projection)')
    if not (is_zero_matrix(matrix*projection - projection)):
        raise ValueError('Failed identity: is_zero_matrix(matrix*projection - projection)')
    if not (is_zero_matrix(updated*projection - projection)):
        raise ValueError('Failed identity: is_zero_matrix(updated*projection - projection)')
    if not (is_zero_matrix(updated*complement - p*matrix*complement)):
        raise ValueError('Failed identity: is_zero_matrix(updated*complement - p*matrix*complement)')

    root5 = sp.sqrt(5)
    delta = t-a
    c = (delta + (a+t)/root5)/2
    d = (delta - (a+t)/root5)/2
    cycle_a = ((root5-1)*c - (root5+1)*d)/2
    cycle_b = (-(root5+1)*c + (root5-1)*d)/2
    if not (sp.simplify(cycle_a - a) == 0):
        raise ValueError('Failed identity: sp.simplify(cycle_a - a) == 0')
    if not (sp.simplify(cycle_b + t) == 0):
        raise ValueError('Failed identity: sp.simplify(cycle_b + t) == 0')
    if not (sp.simplify(2*(c+d) - 2*delta) == 0):
        raise ValueError('Failed identity: sp.simplify(2*(c+d) - 2*delta) == 0')

    # At the common boundary c=p/2 and d=0, the explicit permutation suffices.
    permutation = [0, 1, 4, 3, 2]
    endpoint = (p*matrix.subs(x, half)).extract(permutation, permutation)
    boundary_cycle = sp.Matrix([
        [0,p/2,0,0,p/2], [p/2,0,p/2,0,0],
        [0,p/2,0,p/2,0], [0,0,p/2,0,p/2],
        [p/2,0,0,p/2,0],
    ])
    if not (is_zero_matrix(endpoint - boundary_cycle)):
        raise ValueError('Failed identity: is_zero_matrix(endpoint - boundary_cycle)')
    if not (is_zero_matrix(projection.subs(x, half) - sp.ones(5)/5)):
        raise ValueError('Failed identity: is_zero_matrix(projection.subs(x, half) - sp.ones(5)/5)')

    receipt = {
        "method": "exact symbolic matrix and polynomial identities",
        "full_LM_characteristic_polynomial": str(char_poly),
        "Perron_vector_norm_squared": str(norm_squared),
        "unit_projection_and_rank_one_update_identities_passed": True,
        "circulant_spectral_map_passed": True,
        "equality_join_vertex_order_one_based": [1,2,5,4,3],
        "equality_join_matrix_and_projection_identities_passed": True,
        "all_checks_passed": True,
        "source_note": "paper/main.tex, Section 6",
        "scope_limit": "sign inequalities and exact domain coverage are proved in Section 6",
    }
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
