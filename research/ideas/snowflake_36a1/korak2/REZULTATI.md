# Snowflake, step 2

The numerical target and comparison control are taken from Claude’s [step 2 brief](https://github.com/Aegis-Omega/formal-conjectures/blob/ee4e886c0f764af8e948cd9313b67799e9c1e90e/research/ideas/CODEX_PROMPT_KORAK2.md).

## Cubic twist and a control without an Euler product

Let E be 36a1 and χ the cubic character modulo 9 with χ(2) = exp(2πi/3). PARI/GP 2.15.2 evaluates the twist using exact integer coefficients from `ellan(E,n)` and roots of unity constructed at working precision. `lfuntwist` requires coprime conductors in this version, so the script uses `lfuncreate` with the true twisted coefficients, gamma shifts [0,1] and unknown root number. The `lfunrootres` output agrees with exp(−2πi/9), with error below 10⁻¹¹³ in the 115-digit run. Conjugation gives the opposite sign for the dual. The theta functional equation passes at −382 bits and −447 bits in the two runs at conductor 324.

The conductor also follows from the Hecke description over K = Q(√−3). Write π = √−3. For β integral at (π), $N(1+\pi^3\beta)\equiv1\pmod9$, since the cross term is a trace divisible by 9 and the last term is divisible by 27. But $N(1+\pi^2)=4$ has nontrivial cubic χ. Thus χ∘Norm has conductor exponent 3 at (π). The original CM character is already trivial on $1+(\pi)^2$, so its product with χ∘Norm still has conductor exponent 3 at (π). The prime over 2 retains conductor exponent 1. The induced degree-two conductor is $3\cdot4\cdot27=324$.

For the control use $D(s)=\Lambda(s)+\varepsilon\Lambda_{\rm dual}(s)$, where $\varepsilon=\exp(-2\pi i/9)$. From $\Lambda(s)=\varepsilon\Lambda_{\rm dual}(2-s)$ one gets $D(s)=D(2-s)$ and $D(s)=\varepsilon\overline{D(2-\bar s)}$. The conjugated convention therefore retains the same root number. The PARI implementation multiplies D by $\varepsilon^{-1/2}$, a fixed nonzero factor, so that the coefficients are real and the reflection sign is +1. It preserves the degree, conductor, gamma factor and reflection about the same centre. This construction adds no prescribed roots. To see that it has no normalized Euler product, let cₙ be the Dirichlet coefficients divided by c₁. For coprime indices 7 and 13, the exact difference
$c_{91}-c_7c_{13}=-6/\cos^2(\pi/9)\ne0$
follows from $a_7=-4$, $a_{13}=2$ and the opposite cubic-character values at 7 and 13. PARI obtains −6.79484598859.

| Height range | Function | Hardy sign brackets on the line | Sampled argument-principle total |
| --- | --- | ---: | ---: |
| −30 < t < 30 | Twist | 66 | 66 |
| −30 < t < 30 | Control | 66 | 66 |
| −150 < t < 150 | Twist | 484 | 484 |
| −150 < t < 150 | Control | 480 | 484 |

The control's off-line quartet in classical coordinates is
$$
s=1\pm0.13084370121459424065\;\pm\;137.46501044252434709i,
$$
with independent signs. The root in the upper right was found by subdividing contours and then applying complex Newton iteration inside the box
$[1781/1600,193/160]\times[8795/64,275/2]$, whose sampled winding is one. Conjugation and reflection give the other three roots. In the normalization with centre $1/2$, subtract $1/2$ from the real coordinates.

The reported counts use 115 and 134 significant decimal digits, outer contour mesh steps ≤1/12 and ≤1/24, and Hardy sign brackets of radius $10^{-8}$ around the candidates. The outer contours have real edges −2 and 4. Outside these edges the normalized Dirichlet coefficients are bounded by $d(n)\sqrt n/\cos(\pi/9)$, with d the divisor-count function. For Re s ≥ 4 the resulting tail bound $(\zeta(7/2)^2-1)/\cos(\pi/9)<1$ follows by integral comparison, and reflection handles the left edge. The sampled contour calculations inside the rectangle and the Newton coordinates are numerical. The code does not enclose the contour between samples. [Reproduction log](cubic-control.log)

## Sextic twists

Put $t=a_p(D)=p-N_{\mathrm{aff}}$, for $p\ge5$, $p\nmid D$, $p\equiv1\pmod3$. Three character bits describe the residue.

| Quantity | Test |
| --- | --- |
| $t\equiv0\pmod2$ | D is a cube modulo p |
| $t\equiv2\pmod3$ | D is a square modulo p |
| $4p-t^2\equiv0\pmod9$ | 4D is a cube modulo p |

In the last row the only other possible residue is 3. Together with p mod 9, the three bits determine t mod 18. The uniqueness claim is also a kernel-checked finite modular theorem, `trace_residue_determined`. The sign bit distinguishes the two nonzero classes modulo 3.

The parity row follows from the 2-torsion equation $x^3=-D$. For the second row, count by horizontal fibres. The two values $y=\pm\sqrt D$ contribute one point each when they exist. All other fibres have 0 or 3 points, giving the claimed trace modulo 3. The third row has a pointwise explanation:
1. At a split good prime, the fibre calculation gives t nonzero and the Hasse bound gives |t| < p. Thus p does not divide t and the curve is ordinary. Its geometric endomorphism ring is $\mathbb Z[\omega]$. Indeed ordinary endomorphisms form an order in an imaginary quadratic field, and the order already contains $\mathbb Z[\omega]$ via the order-three automorphism, so it is maximal. Write Frobenius as $\alpha=a+b\omega$. Its norm is p and trace is t, and $4p-t^2=3b^2$.
2. Frobenius acts by a scalar on $E[3]$ exactly when $\alpha-[m]\in3\operatorname{End}(E)$ for some integer m. For the implication from a scalar action, the difference kills $E[3]$ and factors through the separable isogeny [3]. In the integral basis $1,\omega$, the condition is $3\mid b$.
3. A linear automorphism of the two-dimensional $\mathbb F_3$-space fixes all four lines exactly when it is scalar. Here the lines correspond to the four x-coordinates of pairs $\{T,-T\}$ of nonzero points in $E[3]$. The third division polynomial is $3x(x^3+4D)$. Since p is split, its four roots are all rational precisely when 4D is cubic. This proves the gap test independently of the numerical table.

Thus the D = 1 rule is the special case where 4 is cubic iff 2 is cubic. The all-prime proof above uses standard CM and division-polynomial facts. Lean proves the first two character bits for every split good prime in `SexticCharacterBitsV1`. It also checks the modular determination theorem and directly confirms the three tests for all 45 split primes below 500 and all ten twists by computing the actual affine counts, without using CM or a table of supplied traces as an axiom. [Final-module replay](lean-tail-replay.log) · [Finite replay log](lean-sextic.log)

| D | Equivalent cube test for the gap | Outcome for the generalized rule | Carrying over the old test with 2 |
| ---: | --- | --- | --- |
| 2 | Always, since 4D = 8 | EKVIVALENT | NETOČNO |
| 3 | 12 | EKVIVALENT | NETOČNO |
| 4 | 2 | EKVIVALENT | EKVIVALENT |
| 9 | 36 | EKVIVALENT | NETOČNO |
| −1 | 2 | EKVIVALENT | EKVIVALENT |
| −3 | 12 | EKVIVALENT | NETOČNO |
| 6 | 3 | EKVIVALENT | NETOČNO |
| 12 | 6 | EKVIVALENT | NETOČNO |
| 18 | 3 | EKVIVALENT | NETOČNO |
| 36 | 12, since 12·18 = 6³ and 4D = 8·18 | EKVIVALENT | NETOČNO |

The residue sets in the log also give the forbidden pairs. To get the upper sets, start with the eight residues modulo 18 for each of p ≡ 1, 4, 7 modulo 9 with gap 0 or 3 and nonzero trace modulo 3. For D = 2 require gap 0. For D = −1 require an even trace. For D in {4, 9, −3, 36} require trace 2 modulo 3, because these are squares at split primes. For D = 4, trace even is additionally equivalent to gap 0 since 4 and 16 have the same cubic-residue test. The other four twists use the full upper set. The integer run contains a witness for each residue remaining in these upper sets. Reducing the sets modulo 9 gives the corresponding forbidden pairs there.

The integer calculation checks 332 194 split and 332 383 inert primes through $10^7$ per curve, independently compared to PARI `ellap`. The CSV records frequencies by D, p mod 9, t mod 9 and mod 18, and residue tests for D, 2 and 3. One trace residue occurs in each of the 162 observed decoding states. The complete observed residue sets and counts of disagreements with the untwisted rule appear in the log. [Frequency data](sextic-residues.csv) · [Exact integer comparison](sextic.log)

## Reproduction

The initial driver log ends with a shell status 127 because the driver was edited while running. Every Lean and leanchecker command in that log had already returned 0. The final two modules were checked separately against the unchanged, verified prefix. The stable driver below includes both modules.

Run from this directory with PARI/GP 2.15.2 and the Lean 4.33.1 build of Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` on `LEAN_PATH`.

```bash
gp -fq cubic-control.gp
python3 sextic.py
./replay-sextic.sh
sha256sum -c SHA256SUMS
```
