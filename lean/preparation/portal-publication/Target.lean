import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    let pairCount (v u : Fin n) : ℕ :=
      Nat.card {H : G.Subgraph // H.Connected ∧ v ∈ H.verts ∧ u ∈ H.verts}
    let eccentricNumber (v : Fin n) : ℕ :=
      sInf (Set.range (pairCount v))
    (∀ v w : Fin n, eccentricNumber w ≤ eccentricNumber v) →
      ∀ v w : Fin n, ∃ σ : SimpleGraph.Iso G G, σ v = w
