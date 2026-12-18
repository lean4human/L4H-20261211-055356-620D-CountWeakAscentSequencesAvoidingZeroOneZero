import Mathlib
import Target

theorem getElem_concat_left {α : Type} (l t : List α) (i : ℕ) (h : i < l.length)
    (h' : i < (l ++ t).length) : (l ++ t)[i]'h' = l[i]'h := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h) _

theorem getElem_concat_right {α : Type} (l t : List α) (i : ℕ) (h : l.length ≤ i)
    (h' : i < (l ++ t).length) (h'' : i - l.length < t.length) :
    (l ++ t)[i]'h' = t[i - l.length]'h'' := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp at h
    | succ i =>
      have hi : l.length ≤ i := by simp only [List.length_cons] at h; omega
      have hl1 : ((a :: l) ++ t).length = l.length + 1 + t.length := by simp; omega
      have hl2 : (l ++ t).length = l.length + t.length := by simp
      have hl3 : (a :: l).length = l.length + 1 := by simp
      have h1 : i < (l ++ t).length := by omega
      have h2 : i - l.length < t.length := by omega
      have e1 : ((a :: l) ++ t)[i + 1]'h' = (l ++ t)[i]'h1 := rfl
      rw [e1, ih i hi h1 h2]
      exact getElem_congr_idx (by simp)

theorem mem_concat_iff {α : Type} (l₁ l₂ : List α) (b : α) : b ∈ l₁ ++ l₂ ↔ b ∈ l₁ ∨ b ∈ l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    show b ∈ a :: (l ++ l₂) ↔ b ∈ a :: l ∨ b ∈ l₂
    simp only [List.mem_cons, ih, or_assoc]

theorem forall_concat_iff {α : Type} (l₁ l₂ : List α) (p : α → Prop) :
    (∀ a ∈ l₁ ++ l₂, p a) ↔ (∀ a ∈ l₁, p a) ∧ (∀ a ∈ l₂, p a) := by
  simp only [mem_concat_iff, or_imp, forall_and]

theorem map_concat {α β : Type} (f : α → β) (l₁ l₂ : List α) : (l₁ ++ l₂).map f = l₁.map f ++ l₂.map f := by
  induction l₁ with
  | nil => rfl
  | cons a l ih =>
    show f a :: (l ++ l₂).map f = f a :: (l.map f ++ l₂.map f)
    rw [ih]

theorem pairwise_concat_iff {α : Type} {R : α → α → Prop} (l₁ l₂ : List α) :
    (l₁ ++ l₂).Pairwise R ↔ l₁.Pairwise R ∧ l₂.Pairwise R ∧ ∀ a ∈ l₁, ∀ b ∈ l₂, R a b := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    show (a :: (l ++ l₂)).Pairwise R ↔ (a :: l).Pairwise R ∧ l₂.Pairwise R ∧ ∀ b ∈ a :: l, ∀ c ∈ l₂, R b c
    simp only [List.pairwise_cons, ih, List.mem_cons, forall_concat_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      refine ⟨⟨h1, h3⟩, h4, ?_⟩
      intro b hb
      rcases hb with rfl | hb
      · exact h2
      · exact h5 b hb
    · rintro ⟨⟨h1, h3⟩, h4, h5⟩
      refine ⟨⟨h1, ?_⟩, h3, h4, ?_⟩
      · exact h5 a (by simp)
      · intro b hb
        exact h5 b (by simp [hb])
theorem concat_assoc' {α : Type} (a b c : List α) : a ++ b ++ c = a ++ (b ++ c) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    show x :: (a ++ b ++ c) = x :: (a ++ (b ++ c))
    rw [ih]

theorem concat_cancel_left' {α : Type} (w t₁ t₂ : List α) (h : w ++ t₁ = w ++ t₂) : t₁ = t₂ := by
  have := congrArg (List.drop w.length) h
  simpa using this

theorem reverseRecOn' {α : Type} {motive : List α → Prop} (l : List α)
    (nil : motive []) (snoc : ∀ t x, motive t → motive (t ++ [x])) : motive l := by
  suffices H : ∀ n, ∀ l : List α, l.length = n → motive l by exact H _ l rfl
  intro n
  induction n with
  | zero => intro l hl; rw [List.length_eq_zero_iff.mp hl]; exact nil
  | succ n ih =>
    intro l hl
    have hne : l ≠ [] := by intro h; subst h; simp at hl
    have hd : l.dropLast.length = n := by simp; omega
    have := snoc l.dropLast (l.getLast hne) (ih _ hd)
    rwa [List.dropLast_concat_getLast] at this



def wasc (w : List ℕ) : ℕ :=
  ((Finset.range (w.length - 1)).filter (fun j => w[j]! ≤ w[j + 1]!)).card

def WA (w : List ℕ) : Prop :=
  (0 < w.length → w[0]! = 0) ∧
    ∀ i : ℕ, 0 < i → i < w.length →
      w[i]! ≤ 1 + ((Finset.range (i - 1)).filter (fun j => w[j]! ≤ w[j + 1]!)).card

def Av (w : List ℕ) : Prop :=
  ¬ ∃ i j k : ℕ, i < j ∧ j < k ∧ k < w.length ∧ w[i]! = w[k]! ∧ w[i]! < w[j]!

def Good (w : List ℕ) : Prop := WA w ∧ Av w

theorem get!_eq (l : List ℕ) (i : ℕ) : l[i]! = (l[i]?).getD 0 := by
  simp [getElem!_def]; cases l[i]? <;> rfl

theorem get!_concat_lt (l : List ℕ) (x : ℕ) (i : ℕ) (h : i < l.length) :
    (l ++ [x])[i]! = l[i]! := by
  rw [getElem!_pos (l ++ [x]) i (by simp; omega), getElem!_pos l i h]; simp [h]

theorem get!_concat_len (l : List ℕ) (x : ℕ) : (l ++ [x])[l.length]! = x := by
  rw [getElem!_pos (l ++ [x]) l.length (by simp)]; simp

theorem get!_mem (l : List ℕ) (i : ℕ) (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i h]; exact List.getElem_mem h

theorem wasc_concat (l : List ℕ) (x : ℕ) (h : 0 < l.length) :
    wasc (l ++ [x]) = wasc l + if l[l.length - 1]! ≤ x then 1 else 0 := by
  unfold wasc
  have hlen : (l ++ [x]).length - 1 = (l.length - 1) + 1 := by simp; omega
  rw [hlen, Finset.range_add_one, Finset.filter_insert]
  have hcong : ((Finset.range (l.length - 1)).filter (fun j => (l ++ [x])[j]! ≤ (l ++ [x])[j + 1]!)) =
      ((Finset.range (l.length - 1)).filter (fun j => l[j]! ≤ l[j + 1]!)) := by
    apply Finset.filter_congr
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [get!_concat_lt l x j (by omega), get!_concat_lt l x (j + 1) (by omega)]
  have hnot : l.length - 1 ∉ (Finset.range (l.length - 1)).filter
      (fun j => l[j]! ≤ l[j + 1]!) := by simp
  have hcond : ((l ++ [x])[l.length - 1]! ≤ (l ++ [x])[l.length - 1 + 1]!) ↔ l[l.length - 1]! ≤ x := by
    rw [get!_concat_lt l x (l.length - 1) (by omega), show l.length - 1 + 1 = l.length by omega,
      get!_concat_len]
  rw [hcong]
  by_cases hc : l[l.length - 1]! ≤ x
  · rw [if_pos (hcond.mpr hc), if_pos hc, Finset.card_insert_of_notMem (by exact hnot)]
  · rw [if_neg (fun hh => hc (hcond.mp hh)), if_neg hc, add_zero]

theorem wasc_prefix (l : List ℕ) (x : ℕ) (i : ℕ) (hi : i < l.length) :
    ((Finset.range (i - 1)).filter (fun j => (l ++ [x])[j]! ≤ (l ++ [x])[j + 1]!)) =
      ((Finset.range (i - 1)).filter (fun j => l[j]! ≤ l[j + 1]!)) := by
  apply Finset.filter_congr
  intro j hj
  simp only [Finset.mem_range] at hj
  rw [get!_concat_lt l x j (by omega), get!_concat_lt l x (j + 1) (by omega)]

theorem WA_concat_iff (l : List ℕ) (x : ℕ) (hl : 0 < l.length) :
    WA (l ++ [x]) ↔ WA l ∧ x ≤ 1 + wasc l := by
  constructor
  · rintro ⟨h0, hs⟩
    have h00 := h0 (by simp)
    rw [get!_concat_lt l x 0 hl] at h00
    refine ⟨⟨fun _ => h00, ?_⟩, ?_⟩
    · intro i hi hil
      have := hs i hi (by simp; omega)
      rwa [get!_concat_lt l x i hil, wasc_prefix l x i hil] at this
    · have := hs l.length hl (by simp)
      rw [get!_concat_len] at this
      unfold wasc
      have hc : ((Finset.range (l.length - 1)).filter (fun j => (l ++ [x])[j]! ≤ (l ++ [x])[j + 1]!)) =
        ((Finset.range (l.length - 1)).filter (fun j => l[j]! ≤ l[j + 1]!)) := by
        apply Finset.filter_congr
        intro j hj
        simp only [Finset.mem_range] at hj
        rw [get!_concat_lt l x j (by omega), get!_concat_lt l x (j + 1) (by omega)]
      rwa [hc] at this
  · rintro ⟨⟨h0, hs⟩, hx⟩
    refine ⟨fun _ => ?_, ?_⟩
    · rw [get!_concat_lt l x 0 hl]; exact h0 hl
    · intro i hi hil
      simp at hil
      by_cases h : i < l.length
      · rw [get!_concat_lt l x i h, wasc_prefix l x i h]; exact hs i hi h
      · have : i = l.length := by omega
        subst this
        rw [get!_concat_len]
        unfold wasc at hx
        have hc : ((Finset.range (l.length - 1)).filter (fun j => (l ++ [x])[j]! ≤ (l ++ [x])[j + 1]!)) =
          ((Finset.range (l.length - 1)).filter (fun j => l[j]! ≤ l[j + 1]!)) := by
          apply Finset.filter_congr
          intro j hj
          simp only [Finset.mem_range] at hj
          rw [get!_concat_lt l x j (by omega), get!_concat_lt l x (j + 1) (by omega)]
        rw [hc]; exact hx

theorem WA_entry_le (l : List ℕ) (h : WA l) : ∀ i, i < l.length → l[i]! ≤ 1 + wasc l := by
  intro i hi
  -- wasc monotone in prefix: prove by comparing filters
  have hmono : ∀ m, m ≤ l.length →
      ((Finset.range (m - 1)).filter (fun j => l[j]! ≤ l[j + 1]!)).card ≤ wasc l := by
    intro m hm
    unfold wasc
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    have := h.1 (by omega)
    omega
  · have := h.2 i hpos hi
    have hm := hmono (i + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hm
    have hle : ((Finset.range (i - 1)).filter (fun j => l[j]! ≤ l[j + 1]!)).card ≤
        ((Finset.range i).filter (fun j => l[j]! ≤ l[j + 1]!)).card := by
      apply Finset.card_le_card
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    omega

theorem mem_iff_exists_get! (l : List ℕ) (v : ℕ) : v ∈ l ↔ ∃ i, i < l.length ∧ l[i]! = v := by
  constructor
  · intro hv
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hv
    exact ⟨i, hi, by rw [getElem!_pos l i hi]; exact hie⟩
  · rintro ⟨i, hi, hie⟩
    rw [← hie]; exact get!_mem l i hi

theorem Av_concat_iff (l : List ℕ) (x : ℕ) (hl : Av l) :
    Av (l ++ [x]) ↔ ¬ ∃ i j : ℕ, i < j ∧ j < l.length ∧ l[i]! = x ∧ x < l[j]! := by
  constructor
  · rintro h ⟨i, j, hij, hjl, hi, hj⟩
    apply h
    refine ⟨i, j, l.length, hij, hjl, by simp, ?_, ?_⟩
    · rw [get!_concat_lt l x i (by omega), get!_concat_len]; exact hi
    · rw [get!_concat_lt l x i (by omega), get!_concat_lt l x j hjl, hi]; exact hj
  · intro h hx
    obtain ⟨i, j, k, hij, hjk, hkl, hik, hlt⟩ := hx
    simp at hkl
    by_cases hk : k < l.length
    · apply hl
      refine ⟨i, j, k, hij, hjk, hk, ?_, ?_⟩
      · rwa [get!_concat_lt l x i (by omega), get!_concat_lt l x k hk] at hik
      · rwa [get!_concat_lt l x i (by omega), get!_concat_lt l x j (by omega)] at hlt
    · have hke : k = l.length := by omega
      subst hke
      apply h
      simp only [get!_concat_len] at hik hlt
      refine ⟨i, j, hij, by omega, ?_, ?_⟩
      · rw [← hik]; exact (get!_concat_lt l x i (by omega)).symm
      · rw [get!_concat_lt l x i (by omega)] at hlt; rw [← hik, get!_concat_lt l x i (by omega)]; rw [get!_concat_lt l x j (by omega)] at hlt; exact hlt
open Classical

def Dead (w : List ℕ) (v : ℕ) : Prop :=
  ∃ i j : ℕ, i < j ∧ j < w.length ∧ w[i]! = v ∧ v < w[j]!

noncomputable def liveSet (w : List ℕ) : Finset ℕ :=
  w.toFinset.filter (fun v => ¬ Dead w v)

noncomputable def allowed (w : List ℕ) : Finset ℕ :=
  liveSet w ∪ (Finset.range (wasc w + 2)).filter (fun v => v ∉ w)

noncomputable def lab (w : List ℕ) : List Bool :=
  ((allowed w).sort (· ≤ ·)).map (fun v => decide (v ∈ liveSet w))

theorem Dead_of_not_mem (l : List ℕ) (v : ℕ) (h : ¬ Dead l v) : True := trivial

theorem mem_liveSet (l : List ℕ) (v : ℕ) : v ∈ liveSet l ↔ v ∈ l ∧ ¬ Dead l v := by
  simp [liveSet]

theorem mem_allowed (l : List ℕ) (v : ℕ) :
    v ∈ allowed l ↔ (v ∈ l ∧ ¬ Dead l v) ∨ (v ≤ wasc l + 1 ∧ v ∉ l) := by
  simp [allowed, liveSet, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem Av_prefix (l : List ℕ) (x : ℕ) (h : Av (l ++ [x])) : Av l := by
  intro hx
  obtain ⟨i, j, k, hij, hjk, hkl, hik, hlt⟩ := hx
  apply h
  exact ⟨i, j, k, hij, hjk, by simp; omega, by rwa [get!_concat_lt l x i (by omega), get!_concat_lt l x k hkl],
    by rwa [get!_concat_lt l x i (by omega), get!_concat_lt l x j (by omega)]⟩

theorem Good_concat_iff (l : List ℕ) (x : ℕ) (hl : 0 < l.length) (hg : Good l) :
    Good (l ++ [x]) ↔ x ∈ allowed l := by
  obtain ⟨hwa, hav⟩ := hg
  rw [mem_allowed]
  unfold Good
  rw [WA_concat_iff l x hl, Av_concat_iff l x hav]
  have hdead : (∃ i j : ℕ, i < j ∧ j < l.length ∧ l[i]! = x ∧ x < l[j]!) ↔ Dead l x := Iff.rfl
  rw [hdead]
  constructor
  · rintro ⟨⟨_, hx⟩, hnd⟩
    by_cases hmem : x ∈ l
    · exact Or.inl ⟨hmem, hnd⟩
    · exact Or.inr ⟨by omega, hmem⟩
  · rintro (⟨hmem, hnd⟩ | ⟨hx, hmem⟩)
    · obtain ⟨i, hi, hie⟩ := (mem_iff_exists_get! l x).mp hmem
      have := WA_entry_le l hwa i hi
      rw [hie] at this
      exact ⟨⟨hwa, by omega⟩, hnd⟩
    · refine ⟨⟨hwa, by omega⟩, ?_⟩
      rintro ⟨i, j, hij, hjl, hi, hj⟩
      exact hmem (by rw [← hi]; exact get!_mem l i (by omega))

theorem last_live (l : List ℕ) (hl : 0 < l.length) (hav : Av l) :
    l[l.length - 1]! ∈ liveSet l := by
  rw [mem_liveSet]
  refine ⟨get!_mem l _ (by omega), ?_⟩
  rintro ⟨i, j, hij, hjl, hi, hj⟩
  by_cases hj' : j < l.length - 1
  · apply hav
    exact ⟨i, j, l.length - 1, hij, hj', by omega, hi, hi ▸ hj⟩
  · have : j = l.length - 1 := by omega
    subst this
    omega

theorem live_ge_last (l : List ℕ) (hl : 0 < l.length) (v : ℕ) (hv : v ∈ liveSet l) :
    l[l.length - 1]! ≤ v := by
  rw [mem_liveSet] at hv
  by_contra hlt
  push Not at hlt
  obtain ⟨i, hi, hie⟩ := (mem_iff_exists_get! l v).mp hv.1
  apply hv.2
  have hine : i ≠ l.length - 1 := by
    intro h; subst h; omega
  exact ⟨i, l.length - 1, by omega, by omega, hie, hlt⟩

theorem entry_le_wasc (l : List ℕ) (hwa : WA l) (v : ℕ) (hv : v ∈ l) : v ≤ wasc l + 1 := by
  obtain ⟨i, hi, hie⟩ := (mem_iff_exists_get! l v).mp hv
  rw [← hie]; have := WA_entry_le l hwa i hi; omega

theorem get!_concat_le (l : List ℕ) (x : ℕ) (t : ℕ) (h : t ≤ l.length) :
    (t < l.length ∧ (l ++ [x])[t]! = l[t]!) ∨ (t = l.length ∧ (l ++ [x])[t]! = x) := by
  rcases Nat.lt_or_eq_of_le h with h1 | h1
  · exact Or.inl ⟨h1, get!_concat_lt l x t h1⟩
  · subst h1; exact Or.inr ⟨rfl, get!_concat_len l x⟩

theorem mem_concat (l : List ℕ) (x v : ℕ) : v ∈ l ++ [x] ↔ v ∈ l ∨ v = x := by
  simp

theorem live_concat (l : List ℕ) (x : ℕ) (hl : 0 < l.length) (hg : Good l) (hx : x ∈ allowed l)
    (v : ℕ) : v ∈ liveSet (l ++ [x]) ↔ v = x ∨ (v ∈ liveSet l ∧ x < v) := by
  have hav := hg.2
  have hgx : Good (l ++ [x]) := (Good_concat_iff l x hl hg).mpr hx
  have hlen : (l ++ [x]).length = l.length + 1 := by simp
  -- the added value is live
  have hxlive : x ∈ liveSet (l ++ [x]) := by
    have := last_live (l ++ [x]) (by simp) hgx.2
    rwa [hlen, Nat.add_sub_cancel, get!_concat_len] at this
  -- x is not dead in l, and if x ∈ l it is live
  have hxnd : ¬ Dead l x := by
    rw [mem_allowed] at hx
    rcases hx with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · rintro ⟨i, j, _, _, hi, _⟩
      exact h (by rw [← hi]; exact get!_mem l i (by omega))
  constructor
  · intro hv
    by_cases hvx : v = x
    · exact Or.inl hvx
    right
    rw [mem_liveSet] at hv
    obtain ⟨hvm, hvnd⟩ := hv
    rw [mem_concat] at hvm
    have hvl : v ∈ l := by
      rcases hvm with h | h
      · exact h
      · exact absurd h hvx
    -- v not dead in l
    have hvndl : ¬ Dead l v := by
      rintro ⟨i, j, hij, hjl, hi, hj⟩
      apply hvnd
      exact ⟨i, j, hij, by omega, by rw [get!_concat_lt _ _ i (by omega)]; exact hi,
        by rw [get!_concat_lt _ _ j hjl]; exact hj⟩
    have hvlive : v ∈ liveSet l := (mem_liveSet l v).mpr ⟨hvl, hvndl⟩
    refine ⟨hvlive, ?_⟩
    by_contra hxv
    push Not at hxv
    -- v ≤ x. If v < x then v is dead in the extension; if v = x excluded.
    have hvlt : v < x := by omega
    obtain ⟨i, hi, hie⟩ := (mem_iff_exists_get! l v).mp hvl
    apply hvnd
    refine ⟨i, l.length, by omega, by omega, by rw [get!_concat_lt _ _ i hi]; exact hie, ?_⟩
    rw [get!_concat_len]; exact hvlt
  · rintro (rfl | ⟨hvl, hxv⟩)
    · exact hxlive
    · rw [mem_liveSet] at hvl ⊢
      refine ⟨(mem_concat l x v).mpr (Or.inl hvl.1), ?_⟩
      rintro ⟨i, j, hij, hjl, hi, hj⟩
      rw [hlen] at hjl
      have hi' := get!_concat_le l x i (by omega)
      have hj' := get!_concat_le l x j (by omega)
      rcases hj' with ⟨hjl', hje⟩ | ⟨hje', hje⟩
      · rcases hi' with ⟨hil', hie⟩ | ⟨hie', hie⟩
        · apply hvl.2
          exact ⟨i, j, hij, hjl', by rw [← hie]; exact hi, by rw [← hje]; exact hj⟩
        · omega
      · -- j is the last position, value x
        rcases hi' with ⟨hil', hie⟩ | ⟨hie', hie⟩
        · -- v = l[i], and x > v, so v dead in l unless... x > v contradicts x < v
          rw [hje] at hj
          rw [hie] at hi
          omega
        · omega

theorem wasc_concat_last (l : List ℕ) (x : ℕ) (hl : 0 < l.length) (hav : Av l) :
    wasc (l ++ [x]) = wasc l + if l[l.length - 1]! ≤ x then 1 else 0 :=
  wasc_concat l x hl


theorem allowed_concat (l : List ℕ) (x : ℕ) (hl : 0 < l.length) (hg : Good l) (hx : x ∈ allowed l)
    (v : ℕ) :
    v ∈ allowed (l ++ [x]) ↔
      (v < x ∧ v ∈ allowed l ∧ v ∉ liveSet l) ∨ v = x ∨ (x < v ∧ v ∈ allowed l) ∨
        (v = wasc l + 2 ∧ l[l.length - 1]! ≤ x) := by
  have hwa := hg.1
  have hwc := wasc_concat l x hl
  have hlive := live_concat l x hl hg hx v
  rw [mem_allowed (l ++ [x]) v] at *
  constructor
  · rintro (hlv | ⟨hvle, hvnm⟩)
    · have hlv : v ∈ liveSet (l ++ [x]) := (mem_liveSet _ _).mpr hlv
      rw [hlive] at hlv
      rcases hlv with rfl | ⟨hvl, hxv⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨hxv, (mem_allowed l v).mpr (Or.inl ((mem_liveSet l v).mp hvl))⟩))
    · rw [mem_concat] at hvnm
      push Not at hvnm
      obtain ⟨hvnl, hvnx⟩ := hvnm
      rw [hwc] at hvle
      by_cases hc : l[l.length - 1]! ≤ x
      · rw [if_pos hc] at hvle
        by_cases htop : v = wasc l + 2
        · exact Or.inr (Or.inr (Or.inr ⟨htop, hc⟩))
        · have hvle' : v ≤ wasc l + 1 := by omega
          have hva : v ∈ allowed l := (mem_allowed l v).mpr (Or.inr ⟨hvle', hvnl⟩)
          have hvnlive : v ∉ liveSet l := fun h => hvnl ((mem_liveSet l v).mp h).1
          by_cases hvx : v < x
          · exact Or.inl ⟨hvx, hva, hvnlive⟩
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, hva⟩))
      · rw [if_neg hc] at hvle
        have hvle' : v ≤ wasc l + 1 := by omega
        have hva : v ∈ allowed l := (mem_allowed l v).mpr (Or.inr ⟨hvle', hvnl⟩)
        have hvnlive : v ∉ liveSet l := fun h => hvnl ((mem_liveSet l v).mp h).1
        by_cases hvx : v < x
        · exact Or.inl ⟨hvx, hva, hvnlive⟩
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, hva⟩))
  · rintro (⟨hvx, hva, hvnlive⟩ | rfl | ⟨hxv, hva⟩ | ⟨hvt, hc⟩)
    · have hva := (mem_allowed l v).mp hva
      have hvnl : v ∉ l := by
        rcases hva with h | ⟨_, h⟩
        · exact absurd ((mem_liveSet l v).mpr h) hvnlive
        · exact h
      have hvle : v ≤ wasc l + 1 := by
        rcases hva with h | ⟨h, _⟩
        · exact entry_le_wasc l hwa v h.1
        · exact h
      right
      refine ⟨?_, ?_⟩
      · rw [hwc]; split_ifs <;> omega
      · rw [mem_concat]; push Not; exact ⟨hvnl, by omega⟩
    · left; apply (mem_liveSet _ _).mp
      rw [hlive]
      exact Or.inl rfl
    · have hva := (mem_allowed l v).mp hva
      by_cases hvl : v ∈ liveSet l
      · left; apply (mem_liveSet _ _).mp
        rw [hlive]
        exact Or.inr ⟨hvl, hxv⟩
      · have hvnl : v ∉ l := by
          rcases hva with h | ⟨_, h⟩
          · exact absurd ((mem_liveSet l v).mpr h) hvl
          · exact h
        have hvle : v ≤ wasc l + 1 := by
          rcases hva with h | ⟨h, _⟩
          · exact entry_le_wasc l hwa v h.1
          · exact h
        right
        refine ⟨?_, ?_⟩
        · rw [hwc]; split_ifs <;> omega
        · rw [mem_concat]; push Not; exact ⟨hvnl, by omega⟩
    · right
      subst hvt
      refine ⟨?_, ?_⟩
      · rw [hwc, if_pos hc]
      · rw [mem_concat]; push Not
        constructor
        · intro h
          have := entry_le_wasc l hwa _ h
          omega
        · have hxle : x ≤ wasc l + 1 := by
            have hx := (mem_allowed l x).mp hx
            rcases hx with h | ⟨h, _⟩
            · exact entry_le_wasc l hwa x h.1
            · exact h
          omega

noncomputable def srt (w : List ℕ) : List ℕ := (allowed w).sort (· ≤ ·)

theorem lab_eq (w : List ℕ) : lab w = (srt w).map (fun v => decide (v ∈ liveSet w)) := rfl

theorem mem_srt (w : List ℕ) (v : ℕ) : v ∈ srt w ↔ v ∈ allowed w := Finset.mem_sort _

theorem srt_sorted (w : List ℕ) : (srt w).SortedLT := Finset.sortedLT_sort _

theorem srt_get_mem (w : List ℕ) (i : ℕ) (hi : i < (srt w).length) : (srt w)[i] ∈ allowed w :=
  (mem_srt w _).mp (List.getElem_mem hi)

theorem filter_map_label (l : List ℕ) (L : List ℕ) :
    (L.map (fun v => decide (v ∈ liveSet l))).filter (fun b => !b) =
      (L.filter (fun v => decide (v ∉ liveSet l))).map (fun v => decide (v ∈ liveSet l)) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    by_cases h : a ∈ liveSet l <;> simp [h, ih]

theorem mem_take_srt (l : List ℕ) (i : ℕ) (hi : i < (srt l).length) (v : ℕ) :
    v ∈ (srt l).take i ↔ ∃ j, ∃ hj : j < (srt l).length, j < i ∧ (srt l)[j] = v := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j, hj, hje⟩
    exact ⟨j, by omega, by omega, hje⟩
  · rintro ⟨j, hj, hji, hje⟩
    exact ⟨j, by omega, hje⟩

theorem prefix_contains_true (l : List ℕ) (hl : 0 < l.length) (hav : Av l) (i : ℕ)
    (hi : i < (srt l).length) :
    ((lab l).take (i + 1)).contains true = true ↔ l[l.length - 1]! ≤ (srt l)[i] := by
  have hs := srt_sorted l
  rw [lab_eq, ← List.map_take, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨v, hv, hvt⟩
    rw [List.mem_take_iff_getElem] at hv
    obtain ⟨j, hj, hje⟩ := hv
    have hjl : j < (srt l).length := by omega
    have hji : j ≤ i := by omega
    have hvlive : v ∈ liveSet l := by
      by_contra hn
      simp [hn] at hvt
    have h1 := live_ge_last l hl v hvlive
    have h2 : (srt l)[j] ≤ (srt l)[i] := by
      rcases Nat.lt_or_eq_of_le hji with h | h
      · exact le_of_lt (hs.getElem_lt_getElem_of_lt h)
      · subst h; exact le_rfl
    rw [hje] at h2
    omega
  · intro hle
    have hlast := last_live l hl hav
    have hmem : l[l.length - 1]! ∈ srt l := (mem_srt l _).mpr (by
      rw [mem_allowed]; exact Or.inl ((mem_liveSet l _).mp hlast))
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hmem
    have hji : j ≤ i := by
      by_contra hcon
      push Not at hcon
      have := hs.getElem_lt_getElem_of_lt (hi := hi) (hj := hj) hcon
      omega
    refine ⟨l[l.length - 1]!, ?_, decide_eq_true hlast⟩
    rw [List.mem_take_iff_getElem]
    exact ⟨j, by omega, hje⟩

theorem mem_drop_srt (l : List ℕ) (i : ℕ) (hi : i < (srt l).length) (v : ℕ) :
    v ∈ (srt l).drop (i + 1) ↔ ∃ j, ∃ hj : j < (srt l).length, i < j ∧ (srt l)[j] = v := by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨j, hj, hje⟩
    exact ⟨i + 1 + j, by omega, by omega, hje⟩
  · rintro ⟨j, hj, hij, hje⟩
    refine ⟨j - (i + 1), by omega, ?_⟩
    rw [← hje]
    exact getElem_congr_idx (by omega)

theorem srt_concat (l : List ℕ) (hl : 0 < l.length) (hg : Good l) (i : ℕ)
    (hi : i < (srt l).length) :
    srt (l ++ [(srt l)[i]]) =
      ((srt l).take i).filter (fun v => decide (v ∉ liveSet l)) ++ [(srt l)[i]] ++
        (srt l).drop (i + 1) ++ (if l[l.length - 1]! ≤ (srt l)[i] then [wasc l + 2] else []) := by
  have hs := srt_sorted l
  have hx := srt_get_mem l i hi
  set x := (srt l)[i] with hxdef
  have hpw : ((srt l)).Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp hs
  apply List.SortedLT.eq_of_mem_iff (srt_sorted _)
  · -- sortedness of candidate
    rw [List.sortedLT_iff_pairwise]
    have htake : (((srt l).take i).filter (fun v => decide (v ∉ liveSet l))).Pairwise (· < ·) :=
      List.Pairwise.filter _ (List.Pairwise.take hpw)
    have hdrop : ((srt l).drop (i + 1)).Pairwise (· < ·) := List.Pairwise.drop hpw
    have hbefore : ∀ v ∈ ((srt l).take i).filter (fun v => decide (v ∉ liveSet l)), v < x := by
      intro v hv
      rw [List.mem_filter] at hv
      rw [mem_take_srt l i hi] at hv
      obtain ⟨⟨j, hj, hji, hje⟩, _⟩ := hv
      rw [← hje]
      exact hs.getElem_lt_getElem_of_lt hji
    have hafter : ∀ v ∈ (srt l).drop (i + 1), x < v := by
      intro v hv
      rw [mem_drop_srt l i hi] at hv
      obtain ⟨j, hj, hij, hje⟩ := hv
      rw [← hje]
      exact hs.getElem_lt_getElem_of_lt hij
    have hdropbound : ∀ v ∈ (srt l).drop (i + 1), v ≤ wasc l + 1 := by
      intro v hv
      have hm : v ∈ srt l := List.mem_of_mem_drop hv
      rw [mem_srt, mem_allowed] at hm
      rcases hm with h | ⟨h, _⟩
      · exact entry_le_wasc l hg.1 v ((mem_liveSet l v).mp ((mem_liveSet l v).mpr h)).1
      · exact h
    repeat rw [pairwise_concat_iff]
    refine ⟨⟨⟨htake, ?_, ?_⟩, hdrop, ?_⟩, ?_, ?_⟩
    · simp
    · intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact hbefore a ha
    · intro a ha b hb
      simp only [mem_concat_iff, List.mem_singleton] at ha
      rcases ha with ha | ha
      · exact lt_trans (hbefore a ha) (hafter b hb)
      · subst ha; exact hafter b hb
    · split_ifs <;> simp
    · intro a ha b hb
      split_ifs at hb with hc
      · simp only [List.mem_singleton] at hb
        subst hb
        simp only [mem_concat_iff, List.mem_singleton] at ha
        have hxb : x ≤ wasc l + 1 := by
          rw [mem_allowed] at hx
          rcases hx with h | ⟨h, _⟩
          · exact entry_le_wasc l hg.1 x h.1
          · exact h
        rcases ha with (ha | ha) | ha
        · have := hbefore a ha; omega
        · subst ha; omega
        · have := hdropbound a ha; omega
      · simp at hb
  · intro v
    rw [mem_srt, allowed_concat l x hl hg hx v]
    simp only [mem_concat_iff, List.mem_filter, List.mem_singleton, List.mem_cons]
    constructor
    · rintro (⟨hvx, hva, hvnl⟩ | hvx | ⟨hxv, hva⟩ | ⟨hvt, hc⟩)
      · left; left; left
        refine ⟨?_, by simp [hvnl]⟩
        rw [mem_take_srt l i hi]
        have hvm : v ∈ srt l := (mem_srt l v).mpr hva
        obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hvm
        refine ⟨j, hj, ?_, hje⟩
        by_contra hcon
        push Not at hcon
        have : x ≤ (srt l)[j] := by
          rcases Nat.lt_or_eq_of_le hcon with h | h
          · exact le_of_lt (hs.getElem_lt_getElem_of_lt h)
          · subst h; exact le_rfl
        omega
      · left; left; right; exact Or.inl hvx
      · left; right
        rw [mem_drop_srt l i hi]
        have hvm : v ∈ srt l := (mem_srt l v).mpr hva
        obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hvm
        refine ⟨j, hj, ?_, hje⟩
        by_contra hcon
        push Not at hcon
        have : (srt l)[j] ≤ x := by
          rcases Nat.lt_or_eq_of_le hcon with h | h
          · exact le_of_lt (hs.getElem_lt_getElem_of_lt h)
          · subst h; exact le_rfl
        omega
      · right
        rw [if_pos hc]
        simp [hvt]
    · rintro (((⟨hvtake, hvnl⟩ | hvx) | hvdrop) | htop)
      · rw [mem_take_srt l i hi] at hvtake
        obtain ⟨j, hj, hji, hje⟩ := hvtake
        have hvx : v < x := by
          rw [← hje]; exact hs.getElem_lt_getElem_of_lt hji
        refine Or.inl ⟨hvx, (mem_srt l v).mp (by rw [← hje]; exact List.getElem_mem hj), ?_⟩
        simpa using hvnl
      · exact Or.inr (Or.inl (hvx.resolve_right (by simp)))
      · rw [mem_drop_srt l i hi] at hvdrop
        obtain ⟨j, hj, hij, hje⟩ := hvdrop
        have hxv : x < v := by
          rw [← hje]; exact hs.getElem_lt_getElem_of_lt hij
        exact Or.inr (Or.inr (Or.inl ⟨hxv, (mem_srt l v).mp (by rw [← hje]; exact List.getElem_mem hj)⟩))
      · split_ifs at htop with hc
        · simp only [List.mem_singleton] at htop
          exact Or.inr (Or.inr (Or.inr ⟨htop, hc⟩))
        · simp at htop

def nextSlots (slots : List Bool) (i : ℕ) : List Bool :=
    ((slots.take i).filter (fun used => !used)) ++
      [true] ++ slots.drop (i + 1) ++
      (if (slots.take (i + 1)).contains true then [false] else [])

theorem lab_concat (l : List ℕ) (hl : 0 < l.length) (hg : Good l) (i : ℕ)
    (hi : i < (lab l).length) :
    lab (l ++ [(srt l)[i]!]) = nextSlots (lab l) i := by
  have hlen : (lab l).length = (srt l).length := by rw [lab_eq, List.length_map]
  have hi' : i < (srt l).length := by omega
  have hx := srt_get_mem l i hi'
  set x := (srt l)[i] with hxdef
  have hgx : Good (l ++ [x]) := (Good_concat_iff l x hl hg).mpr hx
  rw [getElem!_pos (srt l) i hi'] at *
  rw [lab_eq, srt_concat l hl hg i hi']
  unfold nextSlots
  rw [lab_eq]
  simp only [map_concat, List.map_cons, List.map_nil, List.map_drop]
  -- labels
  have hlabel_before : (((srt l).take i).filter (fun v => decide (v ∉ liveSet l))).map
      (fun v => decide (v ∈ liveSet (l ++ [x]))) =
      (((srt l).take i).filter (fun v => decide (v ∉ liveSet l))).map (fun _ => false) := by
    apply List.map_congr_left
    intro v hv
    rw [List.mem_filter] at hv
    have hvn : v ∉ liveSet l := by simpa using hv.2
    have hvx : v < x := by
      rw [mem_take_srt l i hi'] at hv
      obtain ⟨j, hj, hji, hje⟩ := hv.1
      rw [← hje]; exact (srt_sorted l).getElem_lt_getElem_of_lt hji
    have : v ∉ liveSet (l ++ [x]) := by
      intro h
      rw [live_concat l x hl hg hx v] at h
      rcases h with h | ⟨h, _⟩
      · omega
      · exact hvn h
    simp [this]
  have hfx : decide (x ∈ liveSet (l ++ [x])) = true := by
    apply decide_eq_true
    rw [live_concat l x hl hg hx x]
    exact Or.inl rfl
  have hlabel_after : ((srt l).drop (i + 1)).map (fun v => decide (v ∈ liveSet (l ++ [x]))) =
      ((srt l).drop (i + 1)).map (fun v => decide (v ∈ liveSet l)) := by
    apply List.map_congr_left
    intro v hv
    rw [mem_drop_srt l i hi'] at hv
    obtain ⟨j, hj, hij, hje⟩ := hv
    have hxv : x < v := by
      rw [← hje]; exact (srt_sorted l).getElem_lt_getElem_of_lt hij
    have hiff : v ∈ liveSet (l ++ [x]) ↔ v ∈ liveSet l := by
      rw [live_concat l x hl hg hx v]
      constructor
      · rintro (h | ⟨h, _⟩)
        · omega
        · exact h
      · intro h; exact Or.inr ⟨h, hxv⟩
    simp [hiff]
  have hbefore_false : (((srt l).take i).filter (fun v => decide (v ∉ liveSet l))).map (fun _ => false) =
      (((srt l).take i).map (fun v => decide (v ∈ liveSet l))).filter (fun b => !b) := by
    rw [filter_map_label]
    symm
    apply List.map_congr_left
    intro v hv
    rw [List.mem_filter] at hv
    have : v ∉ liveSet l := by simpa using hv.2
    simp [this]
  rw [← hxdef]
  simp only [← List.map_drop, ← List.map_take]
  rw [hlabel_before, hfx, hlabel_after, hbefore_false]
  have hcont := prefix_contains_true l hl hg.2 i hi'
  simp only [List.map_take, List.map_drop]
  by_cases hc : l[l.length - 1]! ≤ x
  · have hct : ((List.take (i + 1) ((srt l).map (fun v => decide (v ∈ liveSet l)))).contains true) = true :=
      hcont.mpr hc
    rw [if_pos hc, if_pos (by rw [hct])]
    have htop : decide (wasc l + 2 ∈ liveSet (l ++ [x])) = false := by
      apply decide_eq_false
      intro h
      rw [live_concat l x hl hg hx _] at h
      rcases h with h | ⟨h, _⟩
      · have hxle : x ≤ wasc l + 1 := by
          rw [mem_allowed] at hx
          rcases hx with h' | ⟨h', _⟩
          · exact entry_le_wasc l hg.1 x h'.1
          · exact h'
        omega
      · have := ((mem_liveSet l _).mp h).1
        have := entry_le_wasc l hg.1 _ this
        omega
    simp [htop]
  · have hct : ¬ ((List.take (i + 1) ((srt l).map (fun v => decide (v ∈ liveSet l)))).contains true) = true :=
      fun h => hc (hcont.mp h)
    rw [if_neg hc, if_neg hct]
    simp

noncomputable def completions : ℕ → List Bool → ℕ :=
  Nat.rec (motive := fun _ => List Bool → ℕ) (fun _ => 1)
    (fun _ previous slots =>
      (Finset.range slots.length).sum (fun i => previous (nextSlots slots i)))

noncomputable def cont : ℕ → List ℕ → ℕ :=
  Nat.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 1)
    (fun _ previous w => ∑ a ∈ allowed w, previous (w ++ [a]))

theorem completions_zero (s : List Bool) : completions 0 s = 1 := rfl
theorem completions_succ (d : ℕ) (s : List Bool) :
    completions (d + 1) s = ∑ i ∈ Finset.range s.length, completions d (nextSlots s i) := rfl
theorem cont_zero (w : List ℕ) : cont 0 w = 1 := rfl
theorem cont_succ (d : ℕ) (w : List ℕ) :
    cont (d + 1) w = ∑ a ∈ allowed w, cont d (w ++ [a]) := rfl

theorem Good_concat_left (l : List ℕ) (x : ℕ) (hl : 0 < l.length) (h : Good (l ++ [x])) : Good l := by
  refine ⟨(WA_concat_iff l x hl).mp h.1 |>.1, Av_prefix l x h.2⟩

theorem Good_prefix_left (w t : List ℕ) (hw : 0 < w.length) (h : Good (w ++ t)) : Good w := by
  revert h
  refine reverseRecOn' (motive := fun t => Good (w ++ t) → Good w) t ?_ ?_
  · intro h; simpa using h
  · intro t x ih h
    rw [← concat_assoc'] at h
    exact ih (Good_concat_left (w ++ t) x (by simp; omega) h)

theorem get!_concat_prefix_lt (l t : List ℕ) (i : ℕ) (h : i < l.length) : (l ++ t)[i]! = l[i]! := by
  rw [getElem!_pos (l ++ t) i (by simp; omega), getElem!_pos l i h, getElem_concat_left l t i h _]

theorem Good_zero : Good [0] := by
  constructor
  · refine ⟨fun _ => rfl, ?_⟩
    intro i hi hlt
    simp at hlt; omega
  · rintro ⟨i, j, k, hij, hjk, hk, _, _⟩
    simp at hk; omega

theorem lab_zero : lab [0] = [true, false] := by
  have hlive : liveSet [0] = {0} := by
    ext v
    rw [mem_liveSet]
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨hv, _⟩
      simpa using hv
    · rintro rfl
      refine ⟨by simp, ?_⟩
      rintro ⟨i, j, hij, hj, _, _⟩
      simp at hj; omega
  have hw : wasc [0] = 0 := by simp [wasc]
  have ha : allowed [0] = {0, 1} := by
    ext v
    simp only [mem_allowed, hw, hlive, Finset.mem_singleton]
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_singleton]
    have hnd : ¬ Dead [0] v := by rintro ⟨i, j, hij, hj, _, _⟩; simp at hj; omega
    simp only [hnd, not_false_eq_true, and_true]; omega
  have hs : srt [0] = [0, 1] := by
    unfold srt
    rw [ha]
    have e1 : ({0, 1} : Finset ℕ).sort (· ≤ ·) = (insert 0 ({1} : Finset ℕ)).sort (· ≤ ·) := rfl
    have e2 : ({1} : Finset ℕ).sort (· ≤ ·) = [1] := Finset.sort_singleton _ _
    rw [e1, Finset.sort_insert, e2]
    all_goals simp
  rw [lab_eq, hs]
  simp [hlive]

theorem Good_ne_nil (w : List ℕ) (n : ℕ) (hw : w.length = n + 1) : 0 < w.length := by omega

theorem cont_eq_completions (d : ℕ) : ∀ w : List ℕ, 0 < w.length → Good w →
    cont d w = completions d (lab w) := by
  induction d with
  | zero => intro w _ _; rfl
  | succ d ih =>
    intro w hw hg
    rw [cont_succ, completions_succ]
    have hlen : (lab w).length = (srt w).length := by rw [lab_eq, List.length_map]
    have hcard : (srt w).length = (allowed w).card := Finset.length_sort _
    symm
    apply Finset.sum_bij (fun i _ => (srt w)[i]!)
    · intro i hi
      simp only [Finset.mem_range] at hi
      have hi' : i < (srt w).length := by omega
      rw [getElem!_pos (srt w) i hi']
      exact srt_get_mem w i hi'
    · intro i₁ h₁ i₂ h₂ heq
      simp only [Finset.mem_range] at h₁ h₂
      have h₁' : i₁ < (srt w).length := by omega
      have h₂' : i₂ < (srt w).length := by omega
      rw [getElem!_pos (srt w) i₁ h₁', getElem!_pos (srt w) i₂ h₂'] at heq
      have hnd : (srt w).Nodup := Finset.sort_nodup _ _
      exact (List.Nodup.getElem_inj_iff hnd).mp heq
    · intro a ha
      have ham : a ∈ srt w := (mem_srt w a).mpr ha
      obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp ham
      refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
      rw [getElem!_pos (srt w) i hi]; exact hie
    · intro i hi
      simp only [Finset.mem_range] at hi
      have hi' : i < (srt w).length := by omega
      have hil : i < (lab w).length := by omega
      have hx : (srt w)[i]! ∈ allowed w := by
        rw [getElem!_pos (srt w) i hi']; exact srt_get_mem w i hi'
      have hg' : Good (w ++ [(srt w)[i]!]) := (Good_concat_iff w _ hw hg).mpr hx
      rw [ih _ (by simp) hg', lab_concat w hw hg i hil]

theorem sum_ncard_disjoint {α : Type} (s : Finset ℕ) (F : ℕ → Set α)
    (hfin : ∀ a ∈ s, (F a).Finite)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (F a) (F b)) :
    (⋃ a ∈ s, F a).ncard = ∑ a ∈ s, (F a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    rw [Set.ncard_union_eq ?_ (hfin a (Finset.mem_insert_self a s)) ?_]
    · rw [ih (fun b hb => hfin b (Finset.mem_insert_of_mem hb))
        (fun b hb c hc => hdisj b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc))]
    · rw [Set.disjoint_iUnion₂_right]
      intro b hb
      exact hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    · exact Set.Finite.biUnion s.finite_toSet (fun b hb => hfin b (Finset.mem_insert_of_mem hb))


def Exts (w : List ℕ) (d : ℕ) : Set (List ℕ) := {t | t.length = d ∧ Good (w ++ t)}

theorem entry_bound_concat (w t : List ℕ) (h : Good (w ++ t)) :
    ∀ x ∈ t, x ≤ w.length + t.length + 1 := by
  intro x hx
  obtain ⟨i, hi, hie⟩ := (mem_iff_exists_get! t x).mp hx
  have hlt : w.length + i < (w ++ t).length := by simp; omega
  have h1 := WA_entry_le (w ++ t) h.1 (w.length + i) hlt
  have hget : (w ++ t)[w.length + i]! = x := by
    rw [getElem!_pos (w ++ t) _ hlt, getElem_concat_right w t (w.length + i) (by omega) _ (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [← hie, getElem!_pos t i hi]
  rw [hget] at h1
  have hwc : wasc (w ++ t) ≤ (w ++ t).length := by
    unfold wasc
    calc _ ≤ (Finset.range ((w ++ t).length - 1)).card := Finset.card_filter_le _ _
      _ ≤ (w ++ t).length := by simp
  simp at h1 hwc
  omega

theorem bounded_lists_finite (B d : ℕ) :
    {t : List ℕ | t.length ≤ d ∧ ∀ x ∈ t, x ≤ B}.Finite := by
  haveI : Finite {x : ℕ // x ≤ B} := (Set.finite_le_nat B).to_subtype
  have himg : {t : List ℕ | t.length ≤ d ∧ ∀ x ∈ t, x ≤ B} ⊆
      (List.map Subtype.val) '' {l : List {x : ℕ // x ≤ B} | l.length ≤ d} := by
    rintro t ⟨ht, hb⟩
    refine ⟨t.attachWith (· ≤ B) hb, ?_, ?_⟩
    · simpa using ht
    · exact List.unattach_attachWith
  exact Set.Finite.subset (Set.Finite.image _ (List.finite_length_le _ d)) himg

theorem Exts_finite (w : List ℕ) (d : ℕ) : (Exts w d).Finite := by
  apply Set.Finite.subset (bounded_lists_finite (w.length + d + 1) d)
  rintro t ⟨ht, hg⟩
  refine ⟨by omega, ?_⟩
  intro x hx
  have := entry_bound_concat w t hg x hx
  omega

theorem concat_cancel_prefix (w t₁ t₂ : List ℕ) (h : w ++ t₁ = w ++ t₂) : t₁ = t₂ :=
  concat_cancel_left' w t₁ t₂ h

theorem Exts_count (d : ℕ) : ∀ w : List ℕ, 0 < w.length → Good w →
    (Exts w d).ncard = cont d w := by
  induction d with
  | zero =>
    intro w hw hg
    rw [cont_zero]
    have : Exts w 0 = {[]} := by
      ext t
      simp only [Exts, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ht, _⟩
        exact List.eq_nil_of_length_eq_zero ht
      · rintro rfl
        exact ⟨rfl, by simpa using hg⟩
    rw [this, Set.ncard_singleton]
  | succ d ih =>
    intro w hw hg
    rw [cont_succ]
    -- decompose by head
    let F : ℕ → Set (List ℕ) := fun a => (fun t => a :: t) '' Exts (w ++ [a]) d
    have hunion : Exts w (d + 1) = ⋃ a ∈ allowed w, F a := by
      ext t
      simp only [Exts, Set.mem_setOf_eq, Set.mem_iUnion, F, Set.mem_image]
      constructor
      · rintro ⟨ht, hgood⟩
        rcases t with _ | ⟨a, r⟩
        · simp at ht
        · have hlen : r.length = d := by simp at ht; omega
          have hassoc : w ++ (a :: r) = (w ++ [a]) ++ r := by simp
          rw [hassoc] at hgood
          have hga : Good (w ++ [a]) := Good_prefix_left (w ++ [a]) r (by simp) hgood
          have ha : a ∈ allowed w := (Good_concat_iff w a hw hg).mp hga
          exact ⟨a, ha, r, ⟨hlen, hgood⟩, rfl⟩
      · rintro ⟨a, ha, r, ⟨hr, hgood⟩, rfl⟩
        refine ⟨by simp [hr], ?_⟩
        have hassoc : w ++ (a :: r) = (w ++ [a]) ++ r := by simp
        rw [hassoc]; exact hgood
    rw [hunion]
    rw [sum_ncard_disjoint (allowed w) F]
    · apply Finset.sum_congr rfl
      intro a ha
      have hinj : Function.Injective (fun t : List ℕ => a :: t) := by
        intro x y h; simpa using h
      rw [Set.ncard_image_of_injective _ hinj]
      have hga : Good (w ++ [a]) := (Good_concat_iff w a hw hg).mpr ha
      exact ih (w ++ [a]) (by simp) hga
    · intro a ha
      exact Set.Finite.image _ (Exts_finite _ _)
    · intro a ha b hb hab
      rw [Set.disjoint_left]
      rintro t ⟨x, _, rfl⟩ ⟨y, _, hy⟩
      simp at hy
      exact hab hy.1.symm

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  cases n with
  | zero =>
    have h : ({word : List ℕ | word.length = 0 ∧
        ((0 < word.length → word[0]! = 0) ∧ ∀ i : ℕ, 0 < i → i < word.length →
          word[i]! ≤ 1 + ((Finset.range (i - 1)).filter (fun j => word[j]! ≤ word[j + 1]!)).card) ∧
        ¬ ∃ i j k : ℕ, i < j ∧ j < k ∧ k < word.length ∧
          word[i]! = word[k]! ∧ word[i]! < word[j]!} : Set (List ℕ)) = {[]} := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ht, _⟩
        exact List.eq_nil_of_length_eq_zero ht
      · rintro rfl
        refine ⟨rfl, ⟨fun h => by simp at h, ?_⟩, ?_⟩
        · intro i hi hlt; simp at hlt
        · rintro ⟨i, j, k, _, _, hk, _, _⟩; simp at hk
    rw [h, Set.ncard_singleton]
  | succ d =>
    show _ = completions d [true, false]
    rw [← lab_zero, ← cont_eq_completions d [0] (by simp) Good_zero,
      ← Exts_count d [0] (by simp) Good_zero]
    apply Set.ncard_congr (fun t _ => t.tail)
    · rintro t ⟨ht, hwa, hav⟩
      have hne : t ≠ [] := by
        intro h; subst h; simp at ht
      have h0 : t[0]! = 0 := hwa.1 (by omega)
      have htail : [0] ++ t.tail = t := by
        rcases t with _ | ⟨a, r⟩
        · exact absurd rfl hne
        · have : a = 0 := by simpa using h0
          simp [this]
      refine ⟨?_, ?_⟩
      · have := congrArg List.length htail
        rw [List.length_tail, ht]
        rfl
      · show Good ([0] ++ t.tail)
        rw [htail]
        exact ⟨hwa, hav⟩
    · rintro t₁ t₂ ⟨h1, hwa1, _⟩ ⟨h2, hwa2, _⟩ heq
      have e1 : [0] ++ t₁.tail = t₁ := by
        rcases t₁ with _ | ⟨a, r⟩
        · simp at h1
        · have : a = 0 := by simpa using hwa1.1 (by simp)
          simp [this]
      have e2 : [0] ++ t₂.tail = t₂ := by
        rcases t₂ with _ | ⟨a, r⟩
        · simp at h2
        · have : a = 0 := by simpa using hwa2.1 (by simp)
          simp [this]
      rw [← e1, ← e2, heq]
    · rintro u ⟨hu, hgood⟩
      refine ⟨[0] ++ u, ⟨?_, ?_⟩, ?_⟩
      · simp [hu]
      · exact hgood
      · simp
