import Mathlib

def wishpool_target_prop : Prop :=
  let weakAscent : List ℕ → Prop := fun word =>
    (0 < word.length → word[0]! = 0) ∧
      ∀ i : ℕ, 0 < i → i < word.length →
        word[i]! ≤ 1 + ((Finset.range (i - 1)).filter
          (fun j => word[j]! ≤ word[j + 1]!)).card
  let avoids : List ℕ → Prop := fun word =>
    ¬ ∃ i j k : ℕ, i < j ∧ j < k ∧ k < word.length ∧
      word[i]! = word[k]! ∧ word[i]! < word[j]!
  let nextSlots : List Bool → ℕ → List Bool := fun slots i =>
    ((slots.take i).filter (fun used => !used)) ++
      [true] ++ slots.drop (i + 1) ++
      (if (slots.take (i + 1)).contains true then [false] else [])
  let completions : ℕ → List Bool → ℕ :=
    Nat.rec (motive := fun _ => List Bool → ℕ) (fun _ => 1)
      (fun _ previous slots =>
        (Finset.range slots.length).sum (fun i => previous (nextSlots slots i)))
  ∀ n : ℕ,
    ({word : List ℕ | word.length = n ∧ weakAscent word ∧ avoids word} : Set (List ℕ)).ncard =
      (match n with
       | 0 => 1
       | d + 1 => completions d [true, false])
