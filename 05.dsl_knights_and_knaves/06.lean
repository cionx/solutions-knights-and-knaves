knight_to_knave

have hA : isKnave A
· by_contra h1
  knave_to_knight at h1
  have h2 := knight_said stA h1
  have h3 := h2.left
  exact not_isKnight_and_isKnave h1 h3

have hB : isKnave B
· have h1 := knave_said stA hA
  rw [not_and_or] at h1
  simp at h1
  cases h1
  · contradiction
  · exact h

exact ⟨hA, hB⟩
