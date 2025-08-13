have hz: Zoey
· by_contra h1
  have h2 : Mel := stZn.mp h1
  rw [stM] at h2
  have h3 : Zoey := h2.right
  contradiction

have hnM : ¬ Mel := stZ.mp hz

exact ⟨hz, hnM⟩
