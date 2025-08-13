have hnB : ¬B
· have h1 := stB
  rw [stA] at h1
  intro h2
  have h3 := h1.mp h2
  rw [eq_true h2] at h3
  simp at h3
  rw [← not_iff'] at h3
  simp at h3

have hA : A
· have h1 := stA
  rw [eq_true hnB] at h1
  simp at h1
  exact h1

have hC : C
· have h1 := stB
  rw [eq_true hA, eq_false hnB] at h1
  simp at h1
  exact h1

exact ⟨hA, hnB, hC⟩
