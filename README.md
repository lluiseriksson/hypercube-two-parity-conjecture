# Complete Resolution of Goldwasser and Hansen's Conjecture on the Hypercube Inducibility of Two-Parity Configurations $E(d, i)$

[![Verify Two-Parity Conjecture & Lean 4](https://github.com/lluiseriksson/hypercube-two-parity-conjecture/actions/workflows/verify.yml/badge.svg)](https://github.com/lluiseriksson/hypercube-two-parity-conjecture/actions/workflows/verify.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**License:** MIT (code, Lean 4 formalization) / CC-BY-4.0 (manuscript)

## Main Result

For all integers $n \ge d \ge 3$ and $1 \le i < d$, we resolve **Conjecture 9.4 of Goldwasser and Hansen (*J. Graph Theory* 105(4):501–522, 2024)** completely and unconditionally, proving the exact finite-dimension extremal number:

$$\Lambda(E(d, i), n) = 2^{n-d}\, I(K_{i, d-i}, n) = 2^{n-d} \max_{0 \le m \le n} \left[\binom{m}{i}\binom{n-m}{d-i} + \mathbf{1}_{i \neq d-i}\binom{m}{d-i}\binom{n-m}{i}\right],$$

and hence the exact asymptotic hypercube inducibility for the entire infinite family:

$$\lambda(E(d, i), d) = i(K_{i, d-i}) = \max_{x \in [0, 1/2]} \binom{d}{i}\bigl(x^i (1-x)^{d-i} + \mathbf{1}_{i \neq d-i}\,x^{d-i}(1-x)^i\bigr).$$

Notable newly proved exact constants include:
- $\lambda(E(5, 2)) = \frac{5}{8}$ (saturating Goldwasser–Hansen's Conjecture 9.2 threshold $5/8$),
- $\lambda(E(5, 1)) = \frac{5}{12}$ (attained at the asymmetric irrational split $x^* = \frac{3-\sqrt{3}}{6}$),
- $\lambda(E(6, 1)) = \frac{10\sqrt{10} - 28}{9} \notin \mathbb{Q}$ (**first proven irrational hypercube inducibility constant**),
- $\lambda(E(7, 1)) = \frac{28\sqrt{10}-35}{135} \notin \mathbb{Q}$, $\lambda(E(7, 2)) = \frac{28}{81}$, $\lambda(E(8, 2)) = \frac{35\sqrt{5}-77}{4} \notin \mathbb{Q}$, and cubic irrational $\lambda(E(8, 1)) \approx 0.3926992422$ (algebraic degree 3, minimal polynomial $256\lambda^3 - 62{,}523\lambda^2 + 6{,}912\lambda + 6{,}912 = 0$).

## Reproducibility & Three-Layer Verification

```bash
# 1. Primary pure-stdlib AST-audited zero-float verifier (6/6 checks)
python3 verify/verify_zero_float.py

# 2. Independent cross-verifier (5/5 checks)
python3 verify/verify_cross_and_algebra.py

# 3. Zero-dependency constructive Lean 4.31.0 formalization (0 sorry, 0 warnings, 0 Classical.choice)
cd lean && lake build && .lake/build/bin/two_parity_check
```
