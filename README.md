# Ramsey Multiplicity $c_6$: New All-Time World Record and Lean 4 Formalization

[![Lean 4 Verification](https://github.com/lluiseriksson/ramsey-multiplicity-k6/actions/workflows/lean.yml/badge.svg)](https://github.com/lluiseriksson/ramsey-multiplicity-k6/actions/workflows/lean.yml)

This repository contains an end-to-end **Lean 4 (v4.31.0) + Mathlib** formalization (`0 sorry`, `0 admit`, `0 native_decide`, `0 warnings`, standard axioms `[propext, Classical.choice, Quot.sound]` only) and an independent zero-dependency exact-rational Python verifier establishing a new all-time world record upper bound for the $K_6$ Ramsey multiplicity constant $c_6$:

$$c_6 \le \frac{289494370849637042598350378209237}{6403610278647325900800000000000000000} = 0.740687762935249\ldots \times 2^{-14} < 0.740687763 \times 2^{-14}.$$

## Record Progression for $c_6$

| Year / Source | Construction | Upper bound ($\times 2^{-14}$) | Formalized in Lean 4? |
| :--- | :--- | :--- | :---: |
| Erdős (1962) | Uniform random $G(N, 1/2)$ | $1.000000000000$ | — |
| Thomason (1989) | $\mathbb{F}_2^n$ Cayley construction | $0.936$ | No |
| Jagger–Šťovíček–Thomason (1996) | $\mathbb{F}_2^n$ Cayley construction | $0.7641$ | No |
| Franek (2002) | 1024-block Hamming Cayley graph on $\mathbb{Z}_2^{10}$ | $0.744513802303$ | No |
| SK / SCiEL / Pullagurla (Nov 2026, `C89c`) | 1024-block weighted Cayley step graphons | $0.742255 \to 0.741177$ | No |
| Jacob (`@Jac0xb`, 26 Nov 2026, `C89c`) | 1024-block $VO^-(10,2)+F$ graphon $W_{1024}(p)$ | $0.740698319066$ | Yes |
| **This work (1 Dec 2026)** | **2048-block rank-3 Jordan-block bilinear sign-refinement $W_{2048}(p,\delta)$** | **$0.740687762935$** | **Yes (kernel `rfl`)** |

## Mathematical Construction

Starting from the 1024-block elliptic orthogonal graphon $W_{1024}(p)$ on $\mathbb{F}_2^{10}$ built from the elliptic quadratic form $Q_{10}(x) = x_0x_1 \oplus x_2x_3 \oplus x_4x_5 \oplus x_6x_7 \oplus x_8^2 \oplus x_8x_9 \oplus x_9^2$ and the 32-element bipartite difference set $F = \{z \in \mathbb{F}_2^{10} : (z_8 = 1,\ n_1(z) = 0,\ n_2(z) \equiv 0 \pmod 2) \lor (z_8 = 0,\ z_9 = 1,\ n_1(z) = 4)\}$ (where $n_1(z) = \sum_{i=0}^3 (z_{2i} \oplus z_{2i+1})$ and $n_2(z) = \sum_{i=0}^3 z_{2i} z_{2i+1}$), we introduce a balanced 2048-block doubling on $\{0,1\} \times \mathbb{F}_2^{10}$:

$$W_{2048}(p,\delta)\big((a,x),(b,y)\big) = W_{1024}(p)(x,y) + (-1)^{a \oplus b} E_\delta(x,y),$$

where $E_\delta$ is supported strictly across the bipartition $\mathrm{part}_{10}(x) = x_0 \oplus x_1 \oplus x_8$ on $F$-edges with rank-3 Jordan-block bilinear sign form

$$\beta_{K_3}(x,y) = A(x)A(y) \oplus A(x)B(y) \oplus B(x)B(y) \oplus B(x)C(y) \oplus C(x)C(y)$$

for $A(x) = x_1 \oplus x_3 \oplus x_5 \oplus x_7$, $B(x) = x_8$, $C(x) = x_9$.

By an exact bipartite Eulerian lift identity for $K_6$ (`cliqueSum_liftedGraphon`), only three non-empty bipartite Eulerian subgraphs survive averaging over $\{0,1\}^6$ — $C_4$ (45 copies), $C_6$ (60 copies), and $K_{2,4}$ (15 copies) — yielding the exact closed-form polynomial:

$$\Phi_6\big(W_{2048}(p,\delta)\big) = \Phi_6\big(W_{1024}(p)\big) + \Delta_4(p)\,\delta^4 + \Delta_6(p)\,\delta^6 + \Delta_8(p)\,\delta^8,$$

with:
- $2^{34}\Phi_6(W_{1024}(p)) = 931698 - 439335 p + 332640 p^2 - 48990 p^3 + 31500 p^4 - 8667 p^5 + 3180 p^6 - 960 p^7 + 210 p^8 - 20 p^9$,
- $2^{34}\Delta_4(p) = 810 - 6075 p + 4860 p^2 - 2520 p^3 + 1080 p^4 - 180 p^5$,
- $2^{34}\Delta_6(p) = 120(1-p)^3$,
- $2^{34}\Delta_8(p) = 30$.

Evaluating on the 3-value boundary $\delta = 1 - p$ (graphon entries $\{0, 2p-1, 1\}$) at $(p,\delta) = (1129/1575, 446/1575)$ yields the new world record; the clean dyadic choice $(p,\delta) = (367/512, 145/512)$ also achieves $c_6 \le 0.740687764 \times 2^{-14}$.

## Formal Verification & Reproducibility

### Lean 4 Proof Structure (`RamseyK6/`)

| Module | Role |
| :--- | :--- |
| `Defs.lean` | Finite simple graph $t$-clique density `monoDensity` and asymptotic predicate `IsRamseyMultUpperBound` |
| `FirstMoment.lean` | Finite product-Bernoulli first-moment theorem `graphon_isRamseyMultUpperBound` (zero measure theory) |
| `EulerianLift.lean` | Exact 6-clique bipartite Eulerian lift identity `cliqueSum_liftedGraphon` |
| `BitMask1024.lean`, `VO10Geom.lean` | 1024-bit bitmask engine, `Q10`, `inF`, `part10`, `betaK3`, `W1024`, `E2048` |
| `Symmetry.lean` | $O^-(10,2)$ transvections, $F$-preserving subgroup $G_F$, and 19-generator subgroup $G_{19}$ preserving/transposing $\beta_{K_3}$ on $\operatorname{span}(U)$ |
| `CertBaseR0B0.lean`, `CertBaseF.lean`, `CertDelta.lean` | Compact verified orbit-partition certificates |
| `VO10Base.lean`, `VO10BaseF.lean`, `EvalDeltaKernel.lean` | 10 exact kernel `rfl` certificate evaluations (zero `native_decide`) |
| `BridgeBase.lean`, `BridgeDelta.lean` | Complete soundness proofs connecting all 10 kernel evaluations to `cliqueSum`, `c4Sum`, `c6Sum`, and `k24Sum` |
| `Main.lean` | Headline theorems `ramsey_k6_vo10_bilinear_poly`, `ramsey_k6_world_record_exact`, `ramsey_k6_world_record`, `ramsey_k6_dyadic_record` |

### Build & Audit Locally

```bash
lake exe cache get
lake build RamseyK6
lake env lean CheckAxioms.lean
python3 verify_c6_record.py
```

## License

MIT License — see [LICENSE](LICENSE).
