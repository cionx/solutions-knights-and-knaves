knight_or_knave A with hA hA
· left
  have hB := knight_said stA hA
  have h := knight_said stB hB
  rw [eq_true hA, eq_true hB] at stC
  simp at stC
  have hC := said_knight stC trivial
  exact ⟨hA, hB, hC⟩
· right
  have h1 := isKnave_notisKnightIff.mp hA
  have h2 := knave_said stA hA
  have hB := isKnave_notisKnightIff.mpr h2
  rw [eq_false h1, eq_false h2] at stC
  simp at stC
  have hC := said_knave stC
  simp at hC
  exact ⟨hA, hB, hC⟩
