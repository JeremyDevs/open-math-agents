import OMAStatements.S_mo_48357

namespace OMA.P48357

/-- On `(n/(k+1), n/k]` the quotient `n/q` equals `k`. -/
theorem div_eq_on (n k q : ℕ) (hk : 0 < k) (h1 : n / (k + 1) < q) (h2 : q ≤ n / k) :
    n / q = k := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) h1
  have a1 : q * k ≤ n := (Nat.le_div_iff_mul_le hk).mp h2
  have a2 : n < q * (k + 1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp h1
  apply le_antisymm
  · have : n / q < k + 1 := (Nat.div_lt_iff_lt_mul hq).mpr (by linarith)
    omega
  · exact (Nat.le_div_iff_mul_le hq).mpr (by linarith)

/-- Dirichlet hyperbola identity: `∑_{d ≤ k} n/d = k (n/k) + ∑_{n/k < q ≤ n} n/q`. -/
theorem hyper (n : ℕ) : ∀ k, 1 ≤ k →
    ∑ d ∈ Finset.Ioc 0 k, n / d = k * (n / k) + ∑ q ∈ Finset.Ioc (n / k) n, n / q := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hk0 : 0 < k := hk
    have e1 : n / (k + 1) ≤ n / k := Nat.div_le_div_left (Nat.le_succ k) hk0
    have e2 : n / k ≤ n := Nat.div_le_self n k
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le k), ih,
      ← Finset.sum_Ioc_consecutive _ e1 e2]
    have hc : ∑ q ∈ Finset.Ioc (n / (k + 1)) (n / k), n / q =
        ∑ q ∈ Finset.Ioc (n / (k + 1)) (n / k), k := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.mem_Ioc] at hq
      exact div_eq_on n k q hk0 hq.1 hq.2
    rw [hc, Finset.sum_const, Nat.card_Ioc, smul_eq_mul]
    have h3 : (n / k - n / (k + 1)) * k + (k + 1) * (n / (k + 1)) = k * (n / k) +
        n / (k + 1) := by
      have : n / (k + 1) + (n / k - n / (k + 1)) = n / k := by omega
      nlinarith [this]
    linarith

end OMA.P48357

open OMA.S_mo_48357 OMA.P48357 in
theorem OMA.solution : type_of% @OMA.S_mo_48357.main := by
  intro N hN x hx M hM
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNM : N ≤ M := by
    have : (N : ℝ) ≤ M := by rw [← hM]; nlinarith
    exact_mod_cast this
  have hM0 : 0 < M := lt_of_lt_of_le hN hNM
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  set n := N ^ 2 with hn
  have hnN : n / N = N := by rw [hn, pow_two, Nat.mul_div_cancel _ hN]
  have hxe : (N : ℝ) / x = (n : ℝ) / M := by
    rw [← hM, hn]
    push_cast
    field_simp
  have hfl : ⌊(N : ℝ) / x⌋₊ = n / M := by
    rw [hxe, Nat.floor_div_eq_div]
  have hfr : x * N * Int.fract ((N : ℝ) / x) = ((n % M : ℕ) : ℝ) := by
    rw [hxe, hM, Int.fract_div_natCast_eq_div_natCast_mod]
    field_simp
  rw [hfl, hfr, Finset.Icc_add_one_left_eq_Ioc]
  -- the natural number identity
  have HM := hyper n M (by omega)
  have HN := hyper n N (by omega)
  rw [hnN] at HN
  have e1 : n / M ≤ N := by
    rw [← hnN]
    exact Nat.div_le_div_left hNM hN
  have e2 : N ≤ n := by
    rw [hn, pow_two]
    exact Nat.le_mul_of_pos_left N hN
  have s1 : ∑ d ∈ Finset.Ioc 0 N, n / d + ∑ d ∈ Finset.Ioc N M, n / d =
      ∑ d ∈ Finset.Ioc 0 M, n / d :=
    Finset.sum_Ioc_consecutive (fun d => n / d) (Nat.zero_le N) hNM
  have s2 : ∑ q ∈ Finset.Ioc (n / M) N, n / q + ∑ q ∈ Finset.Ioc N n, n / q =
      ∑ q ∈ Finset.Ioc (n / M) n, n / q :=
    Finset.sum_Ioc_consecutive (fun q => n / q) e1 e2
  have s3 : ∑ k ∈ Finset.Icc N M, n / k = n / N + ∑ k ∈ Finset.Ioc N M, n / k := by
    rw [Finset.Icc_eq_cons_Ioc hNM, Finset.sum_cons]
  have hmod := Nat.mod_add_div n M
  have key : ∑ k ∈ Finset.Icc N M, n / k + n % M =
      ∑ k ∈ Finset.Ioc (n / M) N, n / k + N := by
    rw [s3, hnN]
    have hsq : n = N * N := by rw [hn, pow_two]
    nlinarith [s1, s2, HM, HN, hmod, hsq]
  have key' : ((∑ k ∈ Finset.Icc N M, n / k : ℕ) : ℝ) + ((n % M : ℕ) : ℝ) =
      ((∑ k ∈ Finset.Ioc (n / M) N, n / k : ℕ) : ℝ) + N := by
    exact_mod_cast key
  push_cast at key'
  linarith
