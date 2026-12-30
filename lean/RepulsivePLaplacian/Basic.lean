import Mathlib

/-!
Formal proofs of the core structural lemmas for:
  "Reflected p-Sine Domination and Sharp Conditional Fixed-Ground
   Eigenvalue Ratio Curve for the Repulsive 1D p-Laplacian"
-/

namespace RepulsivePLaplacian

private lemma folded_value_eq
    (P : ℝ) (S : ℝ → ℝ) (h_sym : ∀ t, S (P - t) = S t)
    (x : ℝ) : S x = S (min x (P - x)) := by
  by_cases h : x ≤ P - x
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_not_ge h), h_sym]

private lemma min_mem_Icc
    (P : ℝ) (x : ℝ) (hx0 : 0 ≤ x) (hxP : x ≤ P) :
    min x (P - x) ∈ Set.Icc 0 (P / 2) := by
  refine ⟨le_min hx0 (sub_nonneg.mpr hxP), ?_⟩
  by_cases h : x ≤ P / 2
  · exact le_trans (min_le_left _ _) h
  · have h1 : P - x ≤ P / 2 := by linarith
    exact le_trans (min_le_right _ _) h1

private lemma folded_dist_bound
    (P : ℝ) (hP : 0 < P)
    (j : ℕ) (hj : 2 ≤ j) (r : ℝ) (hr : (j : ℝ) ≤ r) (hr0 : 0 ≤ r)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ (j : ℝ) * P / r)
    (z : ℝ) (hz_min : ∀ m : ℤ, z ≤ |r * x - (m : ℝ) * P|) :
    z ≤ r * min x (P - x) := by
  by_cases hx_half : x ≤ P / 2
  · rw [min_eq_left (by linarith)]
    have h0 := hz_min 0
    simp only [Int.cast_zero, zero_mul, sub_zero] at h0
    rwa [abs_of_nonneg (mul_nonneg hr0 hx0)] at h0
  · have hx_gt : P / 2 < x := lt_of_not_ge hx_half
    rw [min_eq_right (by linarith)]
    have hj_min := hz_min j
    have hj_pos : 0 < j := by omega
    have hr_pos : 0 < r := lt_of_lt_of_le (by exact_mod_cast hj_pos) hr
    have hrx_le : r * x ≤ (j : ℝ) * P := (le_div_iff₀' hr_pos).mp hx1
    have h_abs : |r * x - (j : ℝ) * P| = (j : ℝ) * P - r * x := by
      rw [abs_of_nonpos (sub_nonpos.mpr hrx_le), neg_sub]
    simp only [Int.cast_natCast] at hj_min
    rw [h_abs] at hj_min
    have h_jle : (j : ℝ) * P ≤ r * P := mul_le_mul_of_nonneg_right hr hP.le
    linarith

theorem reflected_chord_domination
    (P : ℝ) (hP : 0 < P)
    (S : ℝ → ℝ)
    (h0 : S 0 = 0)
    (h_nonneg : ∀ t ∈ Set.Icc 0 (P / 2), 0 ≤ S t)
    (h_mono : MonotoneOn S (Set.Icc 0 (P / 2)))
    (h_chord : ∀ a b, 0 < a → a ≤ b → b ≤ P / 2 → S b / b ≤ S a / a)
    (h_sym : ∀ t, S (P - t) = S t)
    (h_abs : ∀ t, ∃ z ∈ Set.Icc 0 (P / 2), |S t| = S z ∧ ∀ m : ℤ, z ≤ |t - (m : ℝ) * P|)
    (j : ℕ) (hj : 2 ≤ j) (r : ℝ) (hr : (j : ℝ) ≤ r)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ (j : ℝ) * P / r) :
    |S (r * x)| ≤ r * S x := by
  have hr_pos : 0 < r := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < j)) hr
  have hr1 : 1 ≤ r := le_trans (by exact_mod_cast (by omega : 1 ≤ j)) hr
  have hxP : x ≤ P := by
    calc x ≤ (j : ℝ) * P / r := hx1
      _ ≤ r * P / r := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr hP.le) hr_pos.le
      _ = P := by field_simp [hr_pos.ne']
  set d := min x (P - x)
  have hd_mem : d ∈ Set.Icc 0 (P / 2) := min_mem_Icc P x hx0 hxP
  have hSx : S x = S d := folded_value_eq P S h_sym x
  rw [hSx]
  rcases h_abs (r * x) with ⟨z, hz_mem, hz_eq, hz_min⟩
  rw [hz_eq]
  have hz_le_rd : z ≤ r * d := folded_dist_bound P hP j hj r hr hr_pos.le x hx0 hx1 z hz_min
  have hSd_nn : 0 ≤ S d := h_nonneg d hd_mem
  by_cases hd0 : d = 0
  · have hz0 : z = 0 := le_antisymm (by simpa [hd0] using hz_le_rd) hz_mem.1
    simp [hz0, hd0, h0]
  · have hd_pos : 0 < d := lt_of_le_of_ne hd_mem.1 (Ne.symm hd0)
    by_cases hzd : z ≤ d
    · calc S z ≤ S d := h_mono hz_mem hd_mem hzd
        _ ≤ r * S d := le_mul_of_one_le_left hSd_nn hr1
    · have hdz : d < z := lt_of_not_ge hzd
      have h_ratio := h_chord d z hd_pos hdz.le hz_mem.2
      have hSz_le : S z ≤ (z / d) * S d := by
        have := mul_le_mul_of_nonneg_right h_ratio (le_trans hd_pos.le hdz.le)
        rw [div_mul_cancel₀ _ (ne_of_gt (lt_trans hd_pos hdz))] at this
        calc S z ≤ (S d / d) * z := this
          _ = (z / d) * S d := by ring
      have h_zdr : z / d ≤ r := (div_le_iff₀ hd_pos).mpr hz_le_rd
      calc S z ≤ (z / d) * S d := hSz_le
        _ ≤ r * S d := mul_le_mul_of_nonneg_right h_zdr hSd_nn

theorem reflected_chord_domination_strict
    (P : ℝ) (hP : 0 < P)
    (S : ℝ → ℝ)
    (h_pos : ∀ t ∈ Set.Ioc 0 (P / 2), 0 < S t)
    (h_mono : MonotoneOn S (Set.Icc 0 (P / 2)))
    (h_chord_strict : ∀ a b, 0 < a → a < b → b ≤ P / 2 → S b / b < S a / a)
    (h_sym : ∀ t, S (P - t) = S t)
    (h_abs : ∀ t, ∃ z ∈ Set.Icc 0 (P / 2), |S t| = S z ∧ ∀ m : ℤ, z ≤ |t - (m : ℝ) * P|)
    (j : ℕ) (hj : 2 ≤ j) (r : ℝ) (hr : (j : ℝ) ≤ r)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < (j : ℝ) * P / r) :
    |S (r * x)| < r * S x := by
  have hr_pos : 0 < r := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < j)) hr
  have hr_gt1 : 1 < r := lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < j)) hr
  have hxP : x < P := by
    calc x < (j : ℝ) * P / r := hx1
      _ ≤ r * P / r := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr hP.le) hr_pos.le
      _ = P := by field_simp [hr_pos.ne']
  set d := min x (P - x)
  have hd_mem : d ∈ Set.Icc 0 (P / 2) := min_mem_Icc P x hx0.le hxP.le
  have hd_pos : 0 < d := lt_min hx0 (sub_pos.mpr hxP)
  have hSd_pos : 0 < S d := h_pos d ⟨hd_pos, hd_mem.2⟩
  have hSx : S x = S d := folded_value_eq P S h_sym x
  rw [hSx]
  rcases h_abs (r * x) with ⟨z, hz_mem, hz_eq, hz_min⟩
  rw [hz_eq]
  have hz_le_rd : z ≤ r * d := folded_dist_bound P hP j hj r hr hr_pos.le x hx0.le hx1.le z hz_min
  by_cases hzd : z ≤ d
  · calc S z ≤ S d := h_mono hz_mem hd_mem hzd
      _ < r * S d := lt_mul_of_one_lt_left hSd_pos hr_gt1
  · have hdz : d < z := lt_of_not_ge hzd
    have h_ratio := h_chord_strict d z hd_pos hdz hz_mem.2
    have hSz_lt : S z < (z / d) * S d := by
      have hz_pos : 0 < z := lt_trans hd_pos hdz
      have := mul_lt_mul_of_pos_right h_ratio hz_pos
      rw [div_mul_cancel₀ _ hz_pos.ne'] at this
      calc S z < (S d / d) * z := this
        _ = (z / d) * S d := by ring
    have h_zdr : z / d ≤ r := (div_le_iff₀ hd_pos).mpr hz_le_rd
    calc S z < (z / d) * S d := hSz_lt
      _ ≤ r * S d := mul_le_mul_of_nonneg_right h_zdr hSd_pos.le

theorem p_prufer_drift_comparison
    (p k r V s_theta s_rtheta : ℝ)
    (hp : 1 < p) (hk : 0 < k) (hr : 1 ≤ r)
    (hV : 0 ≤ V) (hs : 0 ≤ s_theta)
    (hdom : |s_rtheta| ≤ r * s_theta) :
    r * (k - V * s_theta ^ p / ((p - 1) * k ^ (p - 1))) ≤
      r * k - V * |s_rtheta| ^ p / ((p - 1) * (r * k) ^ (p - 1)) := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp.le
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hk_pow : 0 < k ^ (p - 1) := Real.rpow_pos_of_pos hk (p - 1)
  have hr_pow : 0 < r ^ (p - 1) := Real.rpow_pos_of_pos hr_pos (p - 1)
  have hden_k : 0 < (p - 1) * k ^ (p - 1) := mul_pos hp1 hk_pow
  have hs_pow : |s_rtheta| ^ p ≤ (r * s_theta) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) hdom hp0
  have hmul_rs : (r * s_theta) ^ p = r ^ p * s_theta ^ p :=
    Real.mul_rpow hr_pos.le hs
  have hmul_rk : (r * k) ^ (p - 1) = r ^ (p - 1) * k ^ (p - 1) :=
    Real.mul_rpow hr_pos.le hk.le
  have hr_split : r ^ p = r * r ^ (p - 1) := by
    have h1 : (p - 1) + 1 = p := by ring
    conv_lhs => rw [← h1, Real.rpow_add hr_pos, Real.rpow_one]
    ring
  have h_num_le : V * |s_rtheta| ^ p ≤ V * (r * r ^ (p - 1) * s_theta ^ p) := by
    apply mul_le_mul_of_nonneg_left _ hV
    rw [← hr_split, ← hmul_rs]
    exact hs_pow
  have h_div_le :
      V * |s_rtheta| ^ p / ((p - 1) * (r * k) ^ (p - 1)) ≤
        r * (V * s_theta ^ p / ((p - 1) * k ^ (p - 1))) := by
    rw [hmul_rk]
    have h_eq :
        r * (V * s_theta ^ p / ((p - 1) * k ^ (p - 1))) =
          V * (r * r ^ (p - 1) * s_theta ^ p) / ((p - 1) * (r ^ (p - 1) * k ^ (p - 1))) := by
      field_simp [hr_pow.ne', hden_k.ne']
    rw [h_eq]
    exact div_le_div_of_nonneg_right h_num_le (mul_pos hp1 (mul_pos hr_pow hk_pow)).le
  linarith

theorem implicit_root_exists_unique
    (P : ℝ) (hP : 0 < P)
    (F : ℝ → ℝ)
    (hF0 : F 0 = P)
    (hF_cont : ContinuousOn F (Set.Ioi 0))
    (hF_anti : StrictAntiOn F (Set.Ici 0))
    (hF_gt : ∀ s > 0, P / 2 < F s)
    (hF_scale : ∀ a b r, 0 ≤ a → a < b → 1 < r → F (r * a) - F (r * b) < r * (F a - F b))
    (j : ℕ) (hj : 2 ≤ j) (k : ℝ) (hk : 0 < k) :
    ∃! r, r ∈ Set.Ioo (j : ℝ) (2 * (j : ℝ) - 1) ∧
      r * F k = ((j : ℝ) - 1) * P + F (r * k) := by
  set G : ℝ → ℝ := fun r => r * F k - ((j : ℝ) - 1) * P - F (r * k)
  have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hj_gt1 : (1 : ℝ) < (j : ℝ) := by linarith
  have htop_gt : (j : ℝ) < 2 * (j : ℝ) - 1 := by linarith
  have hFk_pos : 0 < F k := by linarith [hF_gt k hk]
  have hG_mono : StrictMonoOn G (Set.Ioi 0) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    have h1 : r₁ * F k < r₂ * F k := mul_lt_mul_of_pos_right hlt hFk_pos
    have h2 : F (r₂ * k) < F (r₁ * k) :=
      hF_anti (Set.mem_Ici.mpr (mul_pos (Set.mem_Ioi.mp hr₁) hk).le)
        (Set.mem_Ici.mpr (mul_pos (Set.mem_Ioi.mp hr₂) hk).le) (mul_lt_mul_of_pos_right hlt hk)
    dsimp only [G]
    linarith
  have hG_cont : ContinuousOn G (Set.Icc (j : ℝ) (2 * (j : ℝ) - 1)) := by
    refine ContinuousOn.sub (ContinuousOn.sub ?_ continuousOn_const) ?_
    · exact continuousOn_id.mul continuousOn_const
    · refine hF_cont.comp (continuousOn_id.mul continuousOn_const) ?_
      intro r hr
      exact mul_pos (lt_of_lt_of_le (by linarith) hr.1) hk
  have hGj : G (j : ℝ) < 0 := by
    have hs := hF_scale 0 k (j : ℝ) le_rfl hk hj_gt1
    rw [mul_zero, hF0] at hs
    dsimp only [G]
    linarith
  have hGtop : 0 < G (2 * (j : ℝ) - 1) := by
    have h_rk : k < (2 * (j : ℝ) - 1) * k := lt_mul_of_one_lt_left hk (by linarith)
    have hF_dec : F ((2 * (j : ℝ) - 1) * k) < F k :=
      hF_anti (Set.mem_Ici.mpr hk.le) (Set.mem_Ici.mpr (le_trans hk.le h_rk.le)) h_rk
    have hF_k_half : P / 2 < F k := hF_gt k hk
    have h1 : (2 * (j : ℝ) - 1) * (F k - P / 2) - (F ((2 * (j : ℝ) - 1) * k) - P / 2) > 0 := by
      have h_mul : F k - P / 2 < (2 * (j : ℝ) - 1) * (F k - P / 2) :=
        lt_mul_of_one_lt_left (sub_pos.mpr hF_k_half) (by linarith)
      linarith
    dsimp only [G]
    linarith
  obtain ⟨r, hr_icc, hr_zero⟩ :=
    intermediate_value_Icc htop_gt.le hG_cont ⟨hGj.le, hGtop.le⟩
  have hr_ne_j : r ≠ (j : ℝ) := by
    intro h
    rw [h] at hr_zero
    linarith
  have hr_ne_top : r ≠ 2 * (j : ℝ) - 1 := by
    intro h
    rw [h] at hr_zero
    linarith
  have hr_ioo : r ∈ Set.Ioo (j : ℝ) (2 * (j : ℝ) - 1) :=
    ⟨lt_of_le_of_ne hr_icc.1 (Ne.symm hr_ne_j), lt_of_le_of_ne hr_icc.2 hr_ne_top⟩
  refine ⟨r, ⟨hr_ioo, by dsimp only [G] at hr_zero; linarith⟩, ?_⟩
  intro r' ⟨hr'_ioo, hr'_eq⟩
  have hr_pos : 0 < r := lt_trans (by linarith) hr_ioo.1
  have hr'_pos : 0 < r' := lt_trans (by linarith) hr'_ioo.1
  have hr'_zero : G r' = 0 := by dsimp only [G]; linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hG_mono hr'_pos hr_pos hlt
    linarith
  · have := hG_mono hr_pos hr'_pos hgt
    linarith

theorem implicit_root_strict_mono_k
    (P : ℝ)
    (F : ℝ → ℝ)
    (hF_anti : StrictAntiOn F (Set.Ioi 0))
    (hF_gt : ∀ s > 0, 0 < F s)
    (hF_scale : ∀ a b r, 0 < a → a < b → 1 < r → F (r * a) - F (r * b) < r * (F a - F b))
    (j : ℕ)
    (k₁ k₂ r₁ r₂ : ℝ) (hk₁ : 0 < k₁) (hk₁₂ : k₁ < k₂)
    (hr₁ : 1 < r₁) (hr₂ : 0 < r₂)
    (heq₁ : r₁ * F k₁ = ((j : ℝ) - 1) * P + F (r₁ * k₁))
    (heq₂ : r₂ * F k₂ = ((j : ℝ) - 1) * P + F (r₂ * k₂)) :
    r₁ < r₂ := by
  have hr₁_pos : 0 < r₁ := lt_trans zero_lt_one hr₁
  have hk₂ : 0 < k₂ := lt_trans hk₁ hk₁₂
  have hs := hF_scale k₁ k₂ r₁ hk₁ hk₁₂ hr₁
  have h1 : r₁ * F k₂ - F (r₁ * k₂) < r₂ * F k₂ - F (r₂ * k₂) := by linarith
  by_contra h_not
  have h_le : r₂ ≤ r₁ := le_of_not_gt h_not
  rcases eq_or_lt_of_le h_le with rfl | h_lt
  · exact lt_irrefl _ h1
  · have hF_k₂_pos : 0 < F k₂ := hF_gt k₂ hk₂
    have hmul : r₂ * F k₂ < r₁ * F k₂ := mul_lt_mul_of_pos_right h_lt hF_k₂_pos
    have hF_dec : F (r₁ * k₂) < F (r₂ * k₂) :=
      hF_anti (mul_pos hr₂ hk₂) (mul_pos hr₁_pos hk₂) (mul_lt_mul_of_pos_right h_lt hk₂)
    linarith

theorem implicit_root_tendsto_top
    (P : ℝ) (hP : 0 < P)
    (F : ℝ → ℝ)
    (hF_gt : ∀ s > 0, P / 2 < F s)
    (hF_lim : Filter.Tendsto F Filter.atTop (nhds (P / 2)))
    (j : ℕ) (hj : 2 ≤ j)
    (r_of : ℝ → ℝ)
    (hr_mem : ∀ k > 0, r_of k ∈ Set.Ioo (j : ℝ) (2 * (j : ℝ) - 1))
    (hr_eq : ∀ k > 0, r_of k * F k = ((j : ℝ) - 1) * P + F (r_of k * k)) :
    Filter.Tendsto r_of Filter.atTop (nhds (2 * (j : ℝ) - 1)) := by
  set T : ℝ := 2 * (j : ℝ) - 1
  have hT_pos : 0 < T := by
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    dsimp only [T]
    linarith
  have h_upper : ∀ᶠ k in Filter.atTop, r_of k ≤ T := by
    filter_upwards [Filter.eventually_gt_atTop 0] with k hk
    exact (hr_mem k hk).2.le
  set lo : ℝ → ℝ := fun k => T - (2 * T / P) * (F k - P / 2)
  have h_lower : ∀ᶠ k in Filter.atTop, lo k ≤ r_of k := by
    filter_upwards [Filter.eventually_gt_atTop 0] with k hk
    have hmem := hr_mem k hk
    have heq := hr_eq k hk
    have hr_pos : 0 < r_of k := by
      have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith [hmem.1]
    have hF_rk : P / 2 < F (r_of k * k) := hF_gt (r_of k * k) (mul_pos hr_pos hk)
    have hF_k : P / 2 < F k := hF_gt k hk
    have h_diff : (T - r_of k) * (P / 2) < T * (F k - P / 2) := by
      have h1 : (T - r_of k) * (P / 2) = r_of k * (F k - P / 2) - (F (r_of k * k) - P / 2) := by
        dsimp only [T]
        linarith
      have h2 : r_of k * (F k - P / 2) < T * (F k - P / 2) :=
        mul_lt_mul_of_pos_right hmem.2 (sub_pos.mpr hF_k)
      linarith
    have h_div : T - r_of k < (2 * T / P) * (F k - P / 2) := by
      have hP2 : 0 < P / 2 := half_pos hP
      have h3 := (lt_div_iff₀ hP2).mpr h_diff
      have h4 : T * (F k - P / 2) / (P / 2) = (2 * T / P) * (F k - P / 2) := by
        field_simp [hP.ne']
      linarith
    dsimp only [lo]
    linarith
  have h_lo_lim : Filter.Tendsto lo Filter.atTop (nhds T) := by
    have h0 : Filter.Tendsto (fun k => F k - P / 2) Filter.atTop (nhds 0) := by
      simpa using hF_lim.sub_const (P / 2)
    have h1 : Filter.Tendsto (fun k => T - (2 * T / P) * (F k - P / 2)) Filter.atTop
        (nhds (T - (2 * T / P) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul h0)
    simpa [lo] using h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo_lim tendsto_const_nhds h_lower h_upper

end RepulsivePLaplacian
