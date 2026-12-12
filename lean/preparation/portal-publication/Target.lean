import Mathlib

/-- A rooted tree on `Fin n`, with each nonroot vertex storing the sign of its incoming edge. -/
structure RatioSignedRootedTree (n : ℕ) where
  root : Fin n
  parent : Fin n → Fin n
  parent_root : parent root = root
  reaches_root : ∀ v, ∃ k : ℕ, (parent^[k]) v = root
  sign : Fin n → Bool
  sign_root : sign root = false

/-- A rooted relabeling and a choice of which parents flip all their outgoing signs. -/
def RatioSignedRootedTree.Equivalent {n : ℕ} (T U : RatioSignedRootedTree n) : Prop :=
  ∃ (relabel : Equiv.Perm (Fin n)) (flip : Fin n → Bool),
    relabel T.root = U.root ∧
    (∀ v, relabel (T.parent v) = U.parent (relabel v)) ∧
    ∀ v, v ≠ T.root → U.sign (relabel v) = (T.sign v ^^ flip (T.parent v))

noncomputable def signedRootedTreeCount (n : ℕ) : ℕ :=
  Nat.card (Quot (RatioSignedRootedTree.Equivalent (n := n)))

/-- Cho, Lee, Masuda and Park, Question 4.5, upper bound for the connected-tree ratios. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    0 < signedRootedTreeCount (n - 1) ∧
      (signedRootedTreeCount n : ℚ) / (signedRootedTreeCount (n - 1) : ℚ) ≤ 4
