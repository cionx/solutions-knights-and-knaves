have hA : A
· have h1 := stAn
  rw [stBn] at h1
  by_contra h2
  have h3 := h1.mp h2
  have ⟨h4, h5⟩ := h3
  have h6 : A ↔ C := iff_of_false h2 h4
  contradiction

have hBC1 := stB
rw [eq_true hA] at hBC1
simp at hBC1
have hBC2 : C ∨ B := stA.mp hA

have hC : C
· have h1 := hBC2
  rw [hBC1] at h1
  simp at h1
  exact h1

have hB := hBC1.mpr hC

exact ⟨hA, hB, hC⟩
