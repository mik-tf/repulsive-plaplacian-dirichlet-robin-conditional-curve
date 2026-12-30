# Provenance

Author model family: Gemini (Google)
Referee model family: ChatGPT (OpenAI)
Priority auditor model family: ChatGPT (OpenAI)

## Commit log

| Date (UTC) | Commit | Milestone |
|---|---|---|
| 2026-12-30 | `92f921413` | Initial manuscript, Lean 4 formalization, zero-libm C99 certificate, and verification suite |
| 2026-12-30 | `a4b156c54` | Round 1 mathematical, visual, and editorial fixes (`O(k^{2-2p})` remainder, threshold qualification, `W^{1,1}` and enumeration proofs) |
| 2026-12-30 | `fd5b9e41f` | Round 2 boundary, intro stiffness, inset figure, and receipt polish |
| 2026-12-30 | `57124db18` | Round 3 minor `[CLLW13]`, `intro/intro.md`, Table 1, and `common.py` alignment |
| 2026-12-30 | `d18b63de2` | Round 4-5 Table 1 and `[BD03]` alignment; independent ChatGPT (OpenAI) `ACCEPT` and `PASS` (9/9) |

## Authorship

- Idea and mathematical direction: Michaël Perreault.
- AI assistance: disclosed in the paper's `Use of AI` section using canonical product-family names (`Gemini (Google)`, `ChatGPT (OpenAI)`), checked by an independent cross-family referee.

## Unformalized-Prose Lemma Inventory

| Lemma / Result | Status (new or cited) | Why not in Lean/C99 | Checked by independent referee family |
|---|---|---|---|
| Lemma 1 (`lem.prufer`: $W^{1,1}$ radial-polar lift, $p$-Prüfer ODE, upward crossings, endpoint enumeration, and $\rho$-reconstruction) | cited / adapted (`Elb79`, `BD03`) | $W^{1,1}$ planar ODE regularity, Jacobian inverse, Prüfer continuation, and converse $\rho$-ODE reconstruction outside Mathlib | ChatGPT (OpenAI) |
| Theorem 1 (analytic $\sin_p$ properties: $\|\cos_p\|^p+\|\sin_p\|^p=1$, concavity on $[0,\pi_p/2]$, reflection/antiperiodicity, folded minimality, and strict right endpoint $r>j$) | cited / elementary (`Elb79`) | Half-linear ODE construction verifying the Lean folding and chord hypotheses ($S(0)=0$, nondecreasing on $[0,P/2]$, $S>0$ on $(0,P/2]$, chord quotient monotonicity, $S(P-t)=S(t)$, and $|S(t)|=S(z)$ with $z\le\|t-mP\|$) outside Mathlib; weak closed-interval and strict interior bounds formalized in Lean 4 for $r\ge j\ge 2$ (`reflected_chord_domination`, `reflected_chord_domination_strict`); strict right endpoint $r>j$ proved analytically | ChatGPT (OpenAI) |
| Theorem 2 Step 1 (explicit $F(k)=\pi_p-\arctan_p(k/A)$ verification of $F(0)=P$, continuity on $(0,\infty)$, strict decrease on $[0,\infty)$, $F\gt \pi_p/2$, scaling concavity $F(ra)-F(rb)\lt r(F(a)-F(b))$ for $0\le a\lt b, r\gt 1$, and $F\to\pi_p/2$) | new | Integral concavity of $\arctan_p$ (integrating $r/(A(1+(rt/A)^p)) \lt r/(A(1+(t/A)^p))$ for $t\gt 0$ from $a$ to $b$) and endpoint limits verifying Lean function hypotheses outside Mathlib; abstract root existence/uniqueness formalized in Lean 4 (`implicit_root_exists_unique`) | ChatGPT (OpenAI) |
| Theorem 2 Steps 2-3 (Gronwall phase comparison, threshold equality at $V\equiv 0$, $b\mapsto\lambda_1(V_{H,b})$ continuity, unattainment, and step-barrier sharpness at rate $O(H^{-1/p})$) | new | Carathéodory $L^1$ Gronwall integration, Rayleigh threshold rigidity, and autonomous first-integral asymptotics outside Mathlib; pointwise drift algebra formalized in Lean 4 (`p_prufer_drift_comparison`) | ChatGPT (OpenAI) |
| Theorem 3 (implicit differentiation $\partial r_*/\partial k \gt 0$, $\partial r_*/\partial \alpha \lt 0$, and two-term $O(k^{2-2p})$ expansion) | new | $C^1$ implicit differentiation and tail integral asymptotics outside Mathlib; abstract monotonicity and squeeze limit formalized in Lean 4 (`implicit_root_strict_mono_k`, `implicit_root_tendsto_top`) | ChatGPT (OpenAI) |
| Corollary 1 (`cor.unrestricted`: unrestricted supremum $(2j-1)^p$ for finite $\alpha \ge 0$ and Dirichlet jump to $j^p$) | new (Dirichlet/Neumann limits compared with `CLLW13`) | Limit passage over Theorem 2 and boundary cases $\alpha=0, \infty$ | ChatGPT (OpenAI) |
| Rational quadrature certifier (`code/certify_plap_dr.c`: derivative error bounds $\|f''\|\le 6, \|g''\|\le 12$, sliver monotonicity, and `uint128` range safety) | new | Analytic integral bounds and manual overflow checks; machine-checked across `-O0 == -O2 == UBSan` and `--selftest` | ChatGPT (OpenAI) |

## Cross-Family Adversarial Priority Audit

Priority auditor model family: ChatGPT (OpenAI)

Independent opposite-family priority audit confirming proof bodies and intermediate estimates of our manuscript arguments and published adjacent-literature formulations (abstracts and Crossref/arXiv records for `doi:10.1090/S0002-9939-2012-11365-6` (`CLLW13`), `doi:10.1002/mana.70320` (`HB26`), `doi:10.1556/SScMath.40.2003.4.1` (`BD03`), `doi:10.1016/0022-0396(91)90048-E` (`DM91`), `doi:10.2307/2046959` (`AB89`), and `Elb79`, beyond title/keyword scans) were checked in the paired literature and news checks. Verdict: CLEAR: prior works address Dirichlet/Neumann ratio bounds (`CLLW13`), single-well density Dirichlet ratios/gaps (`HB26`), and half-linear/Sturm-Liouville background (`Elb79`, `BD03`, `DM91`), without stating the second-quadrant reflected $p$-sine domination lemma or the repulsive fixed-ground conditional curve for $\alpha \gt 0$ and all $p \gt 1$.
