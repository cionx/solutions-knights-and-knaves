have hB : B
· have h1 := stB
  rw [stA] at h1
  rw [not_iff_not] at h1
  by_contra h2
  rw [← not_iff_not] at h1
  have h3 := h1.mp h2
  rw [eq_false h2] at h3
  simp at h3

have hA: A
· have h1 := stA
  rw [eq_true hB] at h1
  simp at h1
  exact h1

have hC : C
· have h1 := stB
  rw [eq_true hA, eq_true hB] at h1
  simp at h1
  exact h1

exact ⟨hA, hB, hC⟩
