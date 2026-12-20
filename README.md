# Three weighted cycles with the same spectrum

[Single-column PDF](reading-edition/main.pdf) · [LaTeX source](reading-edition/main.tex)

[Lean proofs](lean/) · [Scope and assumptions](lean/SCOPE.md) · [Axiom checks for 35 declarations](lean/VERIFICATION.md) · [Replay instructions](lean/REPLAY.md)

An exact example for Samuil Petkov's [*The repeated-pair symmetric nonnegative inverse eigenvalue problem in dimension five*](https://hexagonmath.org/2611.00565v1). The [paper source](paper/main.tex) gives the general statement and proof.

How different can two symmetric, entrywise nonnegative matrices be if their eigenvalues agree? At the point $a=1/3$, $b=-3/4$ of the curved boundary, Section 7 gives a family of five-cycles with spectrum

$$
(1,\ 1/3,\ 1/3,\ -3/4,\ -3/4).
$$

[The example](check_examples.py) takes $\xi=0,1/48,1/24$ in the matrix $C_\xi$ of Theorem 7.2. The three diagonal multisets differ, so no relabeling of the vertices carries any one matrix to another.

## Run the checks

Use Python 3.8 or newer with the standard library. Run this command from the repository root.

~~~sh
python -B check_examples.py
~~~

Each successful run prints the three sorted diagonals and the criterion values from Section 8. A failed check exits with an error even when Python optimization is enabled.

## How the exact calculation works

With $s=-a-b=5/12$, take $x=(1/2-\xi,1/2,s+\xi,1/2,1/2)$ and read indices modulo five. The entries of $C_\xi$ include square roots. The diagonal matrix with $D_{ii}=\sqrt{x_{i-1}x_i}$ cancels them in $R=D^{-1}C_\xi D$. All entries of $R$ are rational. Each row has

$$
R_{i,i+1}=x_{i+1},\qquad R_{i,i-1}=x_{i-2},\qquad R_{ii}=1-x_{i+1}-x_{i-2}.
$$

The script checks nonnegativity and the symmetry condition $D^2 R=R^\mathsf{T} D^2$. Similarity preserves the spectrum, and diagonal similarity also preserves each diagonal entry. For each of the three matrices the first five traces satisfy

$$
\mathrm{tr}(R^k)=1+2a^k+2b^k,\qquad 1\le k\le 5.
$$

Newton's identities then determine the degree-five characteristic polynomial, including the multiplicities.

The last line checks the contrasting example $a=2/5$, $b=-71/100$ from Section 8. The trace is $19/50$, yet both $1+4ab=-17/125$ and $1+a+2b=-1/50$ are negative. The exclusion of this pair follows from the paper's necessity theorem. The example script checks only the arithmetic at this pair and the three explicit realizations above. The general necessity proof and classification of every realization on the arc remain in the paper.

## Optional symbolic checks of the constructions

Section 6 reconstructs known sufficient conditions. The [first script](check_exact_algebra.py) computes characteristic polynomials for the one-positive-eigenvalue case and the linear branch. The [second](check_curved_algebra.py) checks the curved branch, including the Loewy–McDonald matrix, the projection that changes only the Perron eigenvalue, the circulant formulas and the joining endpoint. Both require SymPy and print JSON. The first example above remains independent of SymPy.

```sh
python -m pip install sympy==1.14.0
python -B check_exact_algebra.py
python -B check_curved_algebra.py
```

Both scripts use exact polynomial identities. Section 6 gives the sign conditions and the argument that the constructions cover the stated domain. The three scripts are supplementary to the published source.

## Source and attribution

Samuil Petkov, Department of Physics, École normale supérieure, Université PSL. [*The repeated-pair symmetric nonnegative inverse eigenvalue problem in dimension five*](https://hexagonmath.org/2611.00565v1), Hexagon 2611.00565v1, November 2026. [PDF](https://hexagonmath.org/pdf/2611.00565v1) · [Deposited source](https://hexagonmath.org/src/2611.00565v1) · [ORCID](https://orcid.org/0009-0009-9889-253X)

The files under [paper/](paper/) reproduce the published source without changes under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Verify these files against [SHA256SUMS](SHA256SUMS) with `sha256sum -c SHA256SUMS` from the repository root. The hashes match the [Hexagon file record](https://hexagonmath.org/api/v1/works/2611.00565v1/source).
