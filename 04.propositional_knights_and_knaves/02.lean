have hnA : ¬ A
· intro h1
  have h2 := stA.mp h1
  have h3 : B := h2.left
  rw [stB] at h3
  have h4 := h3.right
  contradiction

rw [eq_true hnA] at stAn stB
simp at stAn stB

have hnC : ¬C
· have h1 := stAn
  rw [stB] at h1
  intro h2
  have h3 := h1 h2
  contradiction

have hnB : ¬ B
· have h1 := hnC
  rw [← stB] at h1
  exact h1

exact ⟨hnA, hnB, hnC⟩
