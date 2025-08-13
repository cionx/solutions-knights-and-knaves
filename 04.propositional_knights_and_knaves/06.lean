have hA : A
· have h1 := stA
  rw [stB] at h1
  by_contra h2
  rw [← not_iff_not] at h1
  have h3 := h1.mp h2
  rw [not_or] at h3
  simp at h3
  have ⟨h4, h5⟩ := h3
  rw [not_iff] at h5
  rw [not_not] at h5
  rw [← h5] at h4
  contradiction

have hnCB : ¬ C ∨ B := stA.mp hA

have hBC : B ↔ ¬C
· have h1 := stB
  rw [eq_true hA] at h1
  simp at h1
  exact h1

have hB : B
· have h1 := hnCB
  rw [← hBC] at h1
  simp at h1
  exact h1

have hnC : ¬C := hBC.mp hB

exact ⟨hA, hB, hnC⟩
