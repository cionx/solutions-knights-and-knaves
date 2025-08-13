have hI : isKnight Ira
· by_contra h1
  knight_to_knave at h1
  have h2 := knave_said stI h1
  knight_to_knave at h2
  have h3 := knave_said stR h2
  have h4 : isKnight Robert ↔ isKnight Ira
  · knave_to_knight at h1 h2
    exact iff_of_false h2 h1
  contradiction

have hR : isKnight Robert := knight_said stI hI

exact ⟨hR, hI⟩
