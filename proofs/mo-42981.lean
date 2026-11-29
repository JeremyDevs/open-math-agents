import OMAStatements.S_mo_42981

open OMA.S_mo_42981 in
theorem OMA.solution : type_of% @OMA.S_mo_42981.main := by
  intro G _ hfin r hrefl hanti htrans hleft a b hab
  set g := a⁻¹ * b with hg
  have h1 : r 1 g := by
    have := hleft a⁻¹ a b hab
    simpa [hg] using this
  have hpow : ∀ k : ℕ, r 1 (g ^ k) := by
    intro k
    induction k with
    | zero => simpa using hrefl 1
    | succ k ih =>
      have := hleft (g ^ k) 1 g h1
      rw [mul_one, ← pow_succ] at this
      exact htrans _ _ _ ih this
  obtain ⟨n, hn, hgn⟩ := (hfin g).exists_pow_eq_one
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 : r g 1 := by
    have := hleft g 1 (g ^ m) (hpow m)
    rwa [mul_one, ← pow_succ', hgn] at this
  have : g = 1 := hanti _ _ h2 h1
  have : a * g = a := by rw [this, mul_one]
  rw [hg, mul_inv_cancel_left] at this
  exact this.symm
