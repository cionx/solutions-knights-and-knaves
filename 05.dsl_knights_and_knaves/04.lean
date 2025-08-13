have hA : isKnight A
· by_contra h1
  knight_to_knave at h1
  have h2 : ¬(isKnave A ∨ isKnave B) := knave_said stA h1
  rw [not_or] at h2
  have h3 : ¬isKnave A := h2.left
  contradiction

have hB : isKnave B
· have h := knight_said stA hA
  cases h
  · exact False.elim (not_isKnight_and_isKnave hA h_1)
  · exact h_1

exact ⟨hA, hB⟩
