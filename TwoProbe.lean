/-!
# Two-probe key-value dictionaries: the encoding is injective

Formal core of the argument in `notes/kv-two-probes.md` and in the note on two probes in
arbitrary space. A static key-value dictionary on `S` cells of `w` bits answers a lookup of
key `x` with two adaptive probes: it reads the cell `a x`, then, depending on its content
`c`, the cell `b x c`, and answers `ans x c d ∈ Option (Word w)` from both contents.

Given a memory `M` that answers correctly for a set `X` of keys with values `φ`, the
*code* of `(M, X)` keeps only
* the contents of the first cells of the present keys (the headers), and
* the contents of the second cells read by the present keys (the set `O`).

The main theorem `decode_code` says that the code alone determines `X` and `φ` on `X`:
a key whose first cell is not a header, or whose second cell is not in `O`, is absent,
and every other key is answered by simulating its lookup. Consequently the map from
inputs to codes is injective (`code_injective`), and a pigeonhole lemma turns this into
the impossibility statement `no_two_probe_dictionary`: if a family of inputs has more
members than there are codes of the admissible shape, some member has no correct memory.

The counting is formalized exactly, without estimates. `Cnt.P b S k` is the number of
partial maps from `S` cells to `b` values with at most `k` defined entries, and
`no_two_probe_count` bounds a family by `P(2^w, S, h) · P(2^w, S, n)` when its members have
at most `n` keys whose first cells lie in at most `h` cells. `Fam.family` builds the hard
family of the note (choose `g` of the chunks, `m` keys in each, any values) and
`Fam.length_family` proves that it has exactly `C(#chunks, g) · C(t, m)^g · 2^{w·g·m}`
members. `Fam.no_two_probe_chunks` puts the two together. Only the last step of the note,
the binomial estimates that turn this inequality into the threshold `u < 90·w·S²/N`, and the
cutting of buckets into chunks, are still on paper.

Only Lean core is used.
-/

namespace TwoProbe

attribute [local instance] Classical.propDecidable

/-- A word of `w` bits. -/
abbrev Word (w : Nat) := Fin (2 ^ w)

/-- A memory of `S` cells of `w` bits. -/
abbrev Mem (S w : Nat) := Fin S → Word w

/-- A static two-probe key-value scheme on keys `K`. -/
structure Scheme (K : Type) (S w : Nat) where
  /-- first cell read by the lookup of a key -/
  a : K → Fin S
  /-- second cell, depending on the content of the first one -/
  b : K → Word w → Fin S
  /-- answer from the two contents: a value, or `none` for an absent key -/
  ans : K → Word w → Word w → Option (Word w)

variable {K : Type} {S w : Nat}

/-- The answer of the lookup of `x` on memory `M`. -/
def Scheme.lookup (D : Scheme K S w) (M : Mem S w) (x : K) : Option (Word w) :=
  D.ans x (M (D.a x)) (M (D.b x (M (D.a x))))

/-- `M` answers correctly for the set `X` with values `φ`. -/
def Scheme.Correct (D : Scheme K S w) (M : Mem S w) (X : K → Prop) (φ : K → Word w) : Prop :=
  ∀ x, D.lookup M x = if X x then some (φ x) else none

/-- Cells that are the first cell of a present key. -/
def Scheme.Hdr (D : Scheme K S w) (X : K → Prop) (c : Fin S) : Prop :=
  ∃ x, X x ∧ D.a x = c

/-- Cells that are the second cell read by a present key. -/
def Scheme.Sec (D : Scheme K S w) (M : Mem S w) (X : K → Prop) (c : Fin S) : Prop :=
  ∃ x, X x ∧ D.b x (M (D.a x)) = c

/-- What the encoding writes: header contents and contents of the second cells. -/
abbrev Code (S w : Nat) := (Fin S → Option (Word w)) × (Fin S → Option (Word w))

/-- The code of a memory for a set of present keys. -/
noncomputable def Scheme.code (D : Scheme K S w) (M : Mem S w) (X : K → Prop) : Code S w :=
  (fun c => if D.Hdr X c then some (M c) else none,
   fun c => if D.Sec M X c then some (M c) else none)

/-- The decoder: it sees only the scheme and the code. -/
def Scheme.decode (D : Scheme K S w) (code : Code S w) (x : K) : Option (Word w) :=
  match code.1 (D.a x) with
  | none => none
  | some c =>
    match code.2 (D.b x c) with
    | none => none
    | some d => D.ans x c d

/-- **Decoding.** From the code of a correct memory, the decoder recovers the set and
the values. -/
theorem decode_code (D : Scheme K S w) (M : Mem S w) (X : K → Prop) (φ : K → Word w)
    (h : D.Correct M X φ) (x : K) :
    D.decode (D.code M X) x = if X x then some (φ x) else none := by
  unfold Scheme.decode Scheme.code
  by_cases hH : D.Hdr X (D.a x)
  · simp only [hH, ↓reduceIte]
    by_cases hO : D.Sec M X (D.b x (M (D.a x)))
    · simp only [hO, ↓reduceIte]
      exact h x
    · simp only [hO, ↓reduceIte]
      -- the second cell is not read by any present key, so `x` is absent
      have hx : ¬ X x := fun hx => hO ⟨x, hx, rfl⟩
      simp [hx]
  · simp only [hH, ↓reduceIte]
    have hx : ¬ X x := fun hx => hH ⟨x, hx, rfl⟩
    simp [hx]

/-- **Injectivity.** Two correct memories with the same code have the same set of keys
and the same values on it. -/
theorem code_injective (D : Scheme K S w) (M M' : Mem S w) (X X' : K → Prop)
    (φ φ' : K → Word w) (h : D.Correct M X φ) (h' : D.Correct M' X' φ')
    (hc : D.code M X = D.code M' X') :
    (∀ x, X x ↔ X' x) ∧ (∀ x, X x → φ x = φ' x) := by
  have e : ∀ x, (if X x then some (φ x) else none) =
      (if X' x then some (φ' x) else none) := by
    intro x
    rw [← decode_code D M X φ h x, ← decode_code D M' X' φ' h' x, hc]
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · have ex := e x
    by_cases hx : X x <;> by_cases hx' : X' x <;> simp_all
  · have ex := e x
    by_cases hx' : X' x <;> simp_all

/-! ## Pigeonhole -/

/-- If `f` is injective on a duplicate-free list `l` and maps it into `m`, then `l` is no
longer than `m`. -/
theorem length_le_of_injOn {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ (l : List α) (m : List β), l.Nodup → (∀ a ∈ l, f a ∈ m) →
      (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → l.length ≤ m.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: l, m, hnd, hmem, hinj => by
    have ha : f a ∈ m := hmem a (List.mem_cons_self ..)
    have hnd' := List.nodup_cons.mp hnd
    have ih := length_le_of_injOn f l (m.erase (f a)) hnd'.2
      (fun b hb => by
        have hne : f b ≠ f a := fun e =>
          hnd'.1 (hinj b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) e ▸ hb)
        exact (List.mem_erase_of_ne hne).mpr (hmem b (List.mem_cons_of_mem _ hb)))
      (fun b hb c hc e => hinj b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc) e)
    rw [List.length_erase_of_mem ha] at ih
    have hpos : 0 < m.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-! ## Impossibility -/

/-- An input: the set of present keys and the values. Values of absent keys are `0`, so
that an input is determined by what a correct memory must answer. -/
structure Input (K : Type) (w : Nat) where
  X : K → Prop
  φ : K → Word w
  normal : ∀ x, ¬ X x → φ x = ⟨0, Nat.two_pow_pos w⟩

/-- Two inputs with the same answers are equal. -/
theorem Input.ext' {p q : Input K w} (hX : ∀ x, p.X x ↔ q.X x)
    (hφ : ∀ x, p.X x → p.φ x = q.φ x) : p = q := by
  cases p with
  | mk X φ n =>
    cases q with
    | mk X' φ' n' =>
      have eX : X = X' := funext fun x => propext (hX x)
      subst eX
      have eφ : φ = φ' := funext fun x => by
        by_cases hx : X x
        · exact hφ x hx
        · rw [n x hx, n' x hx]
      subst eφ
      rfl

/-- **No two-probe dictionary.** Let `F` be a duplicate-free family of inputs, and let
`C` be a list that contains the code of every correct memory for every member of `F`
(in the application: all codes of the admissible shape). If `C` is shorter than `F`,
then some member of `F` has no correct memory. -/
theorem no_two_probe_dictionary (D : Scheme K S w) (F : List (Input K w)) (hF : F.Nodup)
    (C : List (Code S w))
    (hC : ∀ p ∈ F, ∀ M : Mem S w, D.Correct M p.X p.φ → D.code M p.X ∈ C)
    (hlt : C.length < F.length) :
    ¬ ∀ p ∈ F, ∃ M : Mem S w, D.Correct M p.X p.φ := by
  intro hall
  -- choose a correct memory for every member
  let mem : Input K w → Mem S w := fun p =>
    if hp : ∃ M : Mem S w, D.Correct M p.X p.φ then Classical.choose hp else fun _ => 0
  have hmem : ∀ p ∈ F, D.Correct (mem p) p.X p.φ := by
    intro p hp
    have hex := hall p hp
    simp only [mem, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  let f : Input K w → Code S w := fun p => D.code (mem p) p.X
  have hle := length_le_of_injOn f F C hF
    (fun p hp => hC p hp (mem p) (hmem p hp))
    (fun p hp q hq e => by
      obtain ⟨hX, hφ⟩ := code_injective D (mem p) (mem q) p.X q.X p.φ q.φ
        (hmem p hp) (hmem q hq) e
      exact Input.ext' hX hφ)
  omega

end TwoProbe

namespace Cnt

/-- `rng S` lists `0, 1, …, S-1`. -/
def rng : (S : Nat) → List (Fin S)
  | 0 => []
  | S + 1 => (rng S).map Fin.castSucc ++ [Fin.last S]

theorem mem_rng : ∀ {S : Nat} (i : Fin S), i ∈ rng S
  | 0, i => i.elim0
  | S + 1, i => by
    simp only [rng, List.mem_append, List.mem_map, List.mem_singleton]
    by_cases h : i.val < S
    · exact Or.inl ⟨⟨i.val, h⟩, mem_rng _, Fin.ext rfl⟩
    · exact Or.inr (Fin.ext (by simp; omega))

theorem nodup_rng : ∀ S : Nat, (rng S).Nodup
  | 0 => List.nodup_nil
  | S + 1 => by
    simp only [rng]
    rw [List.nodup_append]
    refine ⟨?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    · exact List.Pairwise.map Fin.castSucc (fun a b hab e => hab (Fin.castSucc_inj.mp e)) (nodup_rng S)
    · intro a ha b hb
      simp only [List.mem_map, List.mem_singleton] at ha hb
      obtain ⟨c, _, rfl⟩ := ha
      subst hb
      intro e
      have := congrArg Fin.val e
      simp at this
      omega

variable {α : Type}

/-- Number of defined entries of a partial function on `Fin S`. -/
def cnt {S : Nat} (f : Fin S → Option α) : Nat :=
  ((rng S).filter (fun i => (f i).isSome)).length

def restrict {β : Type} {S : Nat} (f : Fin (S + 1) → β) : Fin S → β := fun i => f i.castSucc

theorem cnt_succ {S : Nat} (f : Fin (S + 1) → Option α) :
    cnt f = cnt (restrict f) + (if (f (Fin.last S)).isSome then 1 else 0) := by
  unfold cnt restrict
  simp only [rng, List.filter_append, List.length_append, List.filter_map, List.length_map]
  congr 1
  by_cases h : (f (Fin.last S)).isSome <;> simp [List.filter, h]

/-- If every defined entry of `f` lies in `A`, then `f` has at most `A.length` of them. -/
theorem cnt_le_of_subset {S : Nat} (f : Fin S → Option α) (A : List (Fin S))
    (h : ∀ i, (f i).isSome → i ∈ A) : cnt f ≤ A.length := by
  unfold cnt
  have nd : ((rng S).filter (fun i => (f i).isSome)).Nodup := (nodup_rng S).filter _
  exact TwoProbe.length_le_of_injOn id _ A nd
    (fun i hi => h i (by simpa using (List.mem_filter.mp hi).2)) (fun _ _ _ _ e => e)

/-- `P b S n` counts the partial functions `Fin S → Option (Fin b)` with at most `n`
defined entries. -/
def P (b : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | S + 1, 0 => P b S 0
  | S + 1, n + 1 => P b S (n + 1) + b * P b S n

theorem P_pos (b : Nat) : ∀ S n, 0 < P b S n
  | 0, _ => by simp [P]
  | S + 1, 0 => by simp only [P]; exact P_pos b S 0
  | S + 1, n + 1 => by simp only [P]; have := P_pos b S (n + 1); omega

theorem P_mono (b S : Nat) : ∀ n, P b S n ≤ P b (S + 1) n
  | 0 => by simp [P]
  | n + 1 => by simp only [P]; omega

/-- A numbering of the partial functions with at most `n` defined entries. -/
def enc (b : Nat) : (S n : Nat) → (Fin S → Option (Fin b)) → Nat
  | 0, _, _ => 0
  | S + 1, n, f =>
    match f (Fin.last S), n with
    | none, n => enc b S n (restrict f)
    | some _, 0 => 0
    | some v, n + 1 => P b S (n + 1) + v.val * P b S n + enc b S n (restrict f)

theorem enc_lt (b : Nat) : ∀ (S n : Nat) (f : Fin S → Option (Fin b)), cnt f ≤ n →
    enc b S n f < P b S n
  | 0, n, f, _ => by simp [enc, P]
  | S + 1, n, f, h => by
    rw [cnt_succ] at h
    unfold enc
    cases hfl : f (Fin.last S) with
    | none =>
      simp [hfl] at h
      simp only [hfl]
      exact Nat.lt_of_lt_of_le (enc_lt b S n _ h) (P_mono b S n)
    | some v =>
      simp [hfl] at h
      cases n with
      | zero => omega
      | succ n =>
        simp only [hfl]
        have ih := enc_lt b S n (restrict f) (by omega)
        have hv : v.val + 1 ≤ b := v.isLt
        have : v.val * P b S n + P b S n ≤ b * P b S n := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv
        simp only [P]; omega

theorem divmod_unique {Q v v' e e' : Nat} (he : e < Q) (he' : e' < Q)
    (h : v * Q + e = v' * Q + e') : v = v' ∧ e = e' := by
  have hv : v = v' := by
    rcases Nat.lt_trichotomy v v' with hl | hl | hl
    · have : (v + 1) * Q ≤ v' * Q := Nat.mul_le_mul_right _ hl
      rw [Nat.succ_mul] at this; omega
    · exact hl
    · have : (v' + 1) * Q ≤ v * Q := Nat.mul_le_mul_right _ hl
      rw [Nat.succ_mul] at this; omega
  subst hv; exact ⟨rfl, by omega⟩

theorem ext_succ {β : Type} {S : Nat} (f g : Fin (S + 1) → β)
    (h1 : restrict f = restrict g) (h2 : f (Fin.last S) = g (Fin.last S)) : f = g := by
  funext i
  by_cases h : i.val < S
  · have : i = (⟨i.val, h⟩ : Fin S).castSucc := Fin.ext rfl
    rw [this]; exact congrFun h1 ⟨i.val, h⟩
  · have : i = Fin.last S := Fin.ext (by simp; omega)
    rw [this]; exact h2

theorem enc_inj (b : Nat) : ∀ (S n : Nat) (f g : Fin S → Option (Fin b)), cnt f ≤ n →
    cnt g ≤ n → enc b S n f = enc b S n g → f = g
  | 0, _, f, g, _, _, _ => funext fun i => i.elim0
  | S + 1, n, f, g, hf, hg, e => by
    rw [cnt_succ] at hf hg
    unfold enc at e
    cases hfl : f (Fin.last S) with
    | none =>
      cases hgl : g (Fin.last S) with
      | none =>
        simp [hfl] at hf; simp [hgl] at hg
        simp only [hfl, hgl] at e
        exact ext_succ f g (enc_inj b S n _ _ hf hg e) (by rw [hfl, hgl])
      | some v' =>
        simp [hfl] at hf; simp [hgl] at hg
        cases n with
        | zero => omega
        | succ n =>
          simp only [hfl, hgl] at e
          have := enc_lt b S (n + 1) _ hf
          omega
    | some v =>
      cases hgl : g (Fin.last S) with
      | none =>
        simp [hfl] at hf; simp [hgl] at hg
        cases n with
        | zero => omega
        | succ n =>
          simp only [hfl, hgl] at e
          have := enc_lt b S (n + 1) _ hg
          omega
      | some v' =>
        simp [hfl] at hf; simp [hgl] at hg
        cases n with
        | zero => omega
        | succ n =>
          simp only [hfl, hgl] at e
          have l1 := enc_lt b S n _ (by omega : cnt (restrict f) ≤ n)
          have l2 := enc_lt b S n _ (by omega : cnt (restrict g) ≤ n)
          obtain ⟨hv, he⟩ := divmod_unique (v := v.val) (v' := v'.val) l1 l2 (by omega)
          have hvv : v = v' := Fin.ext hv
          subst hvv
          exact ext_succ f g (enc_inj b S n _ _ (by omega) (by omega) he) (by rw [hfl, hgl])

end Cnt

namespace TwoProbe
open Cnt

attribute [local instance] Classical.propDecidable

variable {K : Type} {S w : Nat}

/-- Number of a code: both partial functions numbered, the first with at most `h` defined
entries, the second with at most `n`. -/
def codeNum (h n : Nat) (c : Code S w) : Nat :=
  enc (2 ^ w) S h c.1 * P (2 ^ w) S n + enc (2 ^ w) S n c.2

theorem code_cnt (D : Scheme K S w) (M : Mem S w) (X : K → Prop) (h n : Nat) (L : List K)
    (hL : ∀ x, X x → x ∈ L) (hn : L.length ≤ n) (A : List (Fin S)) (hA : A.length ≤ h)
    (hLA : ∀ x ∈ L, D.a x ∈ A) :
    cnt (D.code M X).1 ≤ h ∧ cnt (D.code M X).2 ≤ n := by
  constructor
  · refine Nat.le_trans (cnt_le_of_subset _ A ?_) hA
    intro c hc
    simp only [Scheme.code] at hc
    by_cases hH : D.Hdr X c
    · obtain ⟨x, hx, rfl⟩ := hH; exact hLA x (hL x hx)
    · simp [hH] at hc
  · refine Nat.le_trans (cnt_le_of_subset _ (L.map fun x => D.b x (M (D.a x))) ?_)
      (by rw [List.length_map]; exact hn)
    intro c hc
    simp only [Scheme.code] at hc
    by_cases hO : D.Sec M X c
    · obtain ⟨x, hx, rfl⟩ := hO; exact List.mem_map.mpr ⟨x, hL x hx, rfl⟩
    · simp [hO] at hc

theorem codeNum_lt (h n : Nat) (c : Code S w) (h1 : cnt c.1 ≤ h) (h2 : cnt c.2 ≤ n) :
    codeNum h n c < P (2 ^ w) S h * P (2 ^ w) S n := by
  unfold codeNum
  have l1 := enc_lt (2 ^ w) S h c.1 h1
  have l2 := enc_lt (2 ^ w) S n c.2 h2
  have : (enc (2 ^ w) S h c.1 + 1) * P (2 ^ w) S n ≤ P (2 ^ w) S h * P (2 ^ w) S n :=
    Nat.mul_le_mul_right _ l1
  rw [Nat.succ_mul] at this; omega

theorem codeNum_inj (h n : Nat) (c c' : Code S w) (h1 : cnt c.1 ≤ h) (h2 : cnt c.2 ≤ n)
    (h1' : cnt c'.1 ≤ h) (h2' : cnt c'.2 ≤ n) (e : codeNum h n c = codeNum h n c') : c = c' := by
  unfold codeNum at e
  obtain ⟨e1, e2⟩ := divmod_unique (enc_lt (2 ^ w) S n c.2 h2) (enc_lt (2 ^ w) S n c'.2 h2') e
  have a := enc_inj (2 ^ w) S h c.1 c'.1 h1 h1' e1
  have b := enc_inj (2 ^ w) S n c.2 c'.2 h2 h2' e2
  cases c; cases c'; simp_all

/-- **Counting form.** Let every member of a duplicate-free family `F` of inputs have its
present keys in a list of at most `n` keys whose first cells lie in a list of at most `h`
cells. If `F` has more than `P(2^w, S, h) · P(2^w, S, n)` members, where `P(b, S, k)` is the
number of partial functions from `S` cells to `b` values with at most `k` defined entries,
then some member has no correct memory. -/
theorem no_two_probe_count (D : Scheme K S w) (F : List (Input K w)) (hF : F.Nodup)
    (h n : Nat)
    (hshape : ∀ p ∈ F, ∃ L : List K, (∀ x, p.X x → x ∈ L) ∧ L.length ≤ n ∧
      ∃ A : List (Fin S), A.length ≤ h ∧ ∀ x ∈ L, D.a x ∈ A)
    (hlt : P (2 ^ w) S h * P (2 ^ w) S n < F.length) :
    ¬ ∀ p ∈ F, ∃ M : Mem S w, D.Correct M p.X p.φ := by
  intro hall
  let mem : Input K w → Mem S w := fun p =>
    if hp : ∃ M : Mem S w, D.Correct M p.X p.φ then Classical.choose hp else fun _ => 0
  have hmem : ∀ p ∈ F, D.Correct (mem p) p.X p.φ := by
    intro p hp
    have hex := hall p hp
    simp only [mem, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hc : ∀ p ∈ F, cnt (D.code (mem p) p.X).1 ≤ h ∧ cnt (D.code (mem p) p.X).2 ≤ n := by
    intro p hp
    obtain ⟨L, hL, hn, A, hA, hLA⟩ := hshape p hp
    exact code_cnt D (mem p) p.X h n L hL hn A hA hLA
  let f : Input K w → Nat := fun p => codeNum h n (D.code (mem p) p.X)
  have hle := length_le_of_injOn f F (List.range (P (2 ^ w) S h * P (2 ^ w) S n)) hF
    (fun p hp => List.mem_range.mpr
      (codeNum_lt h n _ (hc p hp).1 (hc p hp).2))
    (fun p hp q hq e => by
      have ec := codeNum_inj h n _ _ (hc p hp).1 (hc p hp).2 (hc q hq).1 (hc q hq).2 e
      obtain ⟨hX, hφ⟩ := code_injective D (mem p) (mem q) p.X q.X p.φ q.φ
        (hmem p hp) (hmem q hq) ec
      exact Input.ext' hX hφ)
  rw [List.length_range] at hle
  omega

end TwoProbe

namespace Fam
open Cnt TwoProbe

/-! ## Binomial coefficients and `k`-element sublists -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

variable {α : Type}

/-- The sublists of `l` with `k` elements, in order. -/
def subs : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: l => (subs k l).map (a :: ·) ++ subs (k + 1) l

theorem length_subs : ∀ (k : Nat) (l : List α), (subs k l).length = binom l.length k
  | 0, l => by cases l <;> simp [subs, binom]
  | k + 1, [] => by simp [subs, binom]
  | k + 1, a :: l => by
    simp only [subs, List.length_append, List.length_map, List.length_cons, binom]
    rw [length_subs k l, length_subs (k + 1) l]

theorem subs_props : ∀ (k : Nat) (l : List α) (s : List α), s ∈ subs k l →
    s.length = k ∧ ∀ x ∈ s, x ∈ l
  | 0, l, s, h => by simp [subs] at h; subst h; simp
  | k + 1, [], s, h => by simp [subs] at h
  | k + 1, a :: l, s, h => by
    simp only [subs, List.mem_append, List.mem_map] at h
    rcases h with ⟨s0, hs0, rfl⟩ | h
    · obtain ⟨h1, h2⟩ := subs_props k l s0 hs0
      refine ⟨by simp [h1], fun x hx => ?_⟩
      simp only [List.mem_cons] at hx ⊢
      rcases hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (h2 x hx)
    · obtain ⟨h1, h2⟩ := subs_props (k + 1) l s h
      exact ⟨h1, fun x hx => List.mem_cons_of_mem _ (h2 x hx)⟩

theorem nodup_append_iff {l₁ l₂ : List α} (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (h : ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b) : (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, h⟩

theorem nodup_map_of_inj {β : Type} (f : α → β) (hf : ∀ a b, f a = f b → a = b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun a b hab e => hab (hf a b e)) h

theorem nodup_subs : ∀ (k : Nat) (l : List α), l.Nodup → (subs k l).Nodup
  | 0, _, _ => by simp [subs]
  | k + 1, [], _ => by simp [subs]
  | k + 1, a :: l, h => by
    have hl := List.nodup_cons.mp h
    simp only [subs]
    refine nodup_append_iff (nodup_map_of_inj _ (fun _ _ e => List.cons.inj e |>.2)
      (nodup_subs k l hl.2)) (nodup_subs (k + 1) l hl.2) ?_
    intro s hs s' hs' e
    obtain ⟨s0, _, rfl⟩ := List.mem_map.mp hs
    have := (subs_props (k + 1) l s' hs').2 a (e ▸ List.mem_cons_self ..)
    exact hl.1 this

/-- Two `k`-element sublists of a duplicate-free list with the same elements are equal. -/
theorem subs_ext : ∀ (k : Nat) (l : List α), l.Nodup → ∀ s s', s ∈ subs k l → s' ∈ subs k l →
    (∀ x, x ∈ s ↔ x ∈ s') → s = s'
  | 0, l, _, s, s', h, h', _ => by simp [subs] at h h'; rw [h, h']
  | k + 1, [], _, s, _, h, _, _ => by simp [subs] at h
  | k + 1, a :: l, hnd, s, s', h, h', e => by
    have hl := List.nodup_cons.mp hnd
    simp only [subs, List.mem_append, List.mem_map] at h h'
    rcases h with ⟨s0, hs0, rfl⟩ | h <;> rcases h' with ⟨s0', hs0', rfl⟩ | h'
    · have : s0 = s0' := subs_ext k l hl.2 s0 s0' hs0 hs0' (fun x => by
        have ex := e x
        simp only [List.mem_cons] at ex
        by_cases hx : x = a
        · subst hx
          have n1 : x ∉ s0 := fun m => hl.1 ((subs_props k l s0 hs0).2 x m)
          have n2 : x ∉ s0' := fun m => hl.1 ((subs_props k l s0' hs0').2 x m)
          simp [n1, n2]
        · simp [hx] at ex; exact ex)
      rw [this]
    · exact absurd ((subs_props (k + 1) l s' h').2 a ((e a).mp (List.mem_cons_self ..))) hl.1
    · exact absurd ((subs_props (k + 1) l s h).2 a ((e a).mpr (List.mem_cons_self ..))) hl.1
    · exact subs_ext (k + 1) l hl.2 s s' h h' e

/-! ## Flattening lemmas -/

theorem length_flatMap_const {β : Type} (f : α → List β) (k : Nat) :
    ∀ l : List α, (∀ a ∈ l, (f a).length = k) → (l.flatMap f).length = l.length * k
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h a (List.mem_cons_self ..), length_flatMap_const f k l
      (fun b hb => h b (List.mem_cons_of_mem _ hb)), Nat.succ_mul, Nat.add_comm]

theorem nodup_flatMap {β : Type} (f : α → List β) :
    ∀ l : List α, l.Nodup → (∀ a ∈ l, (f a).Nodup) →
      (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) → (l.flatMap f).Nodup
  | [], _, _, _ => by simp
  | a :: l, hnd, h1, h2 => by
    have hl := List.nodup_cons.mp hnd
    simp only [List.flatMap_cons]
    refine nodup_append_iff (h1 a (List.mem_cons_self ..))
      (nodup_flatMap f l hl.2 (fun b hb => h1 b (List.mem_cons_of_mem _ hb))
        (fun b hb c hc => h2 b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc))) ?_
    intro x hx y hy e
    subst e
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hy
    exact h2 a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb)
      (fun e => hl.1 (e ▸ hb)) x hx hxb

end Fam

namespace Fam
open Cnt TwoProbe

variable {K : Type} [DecidableEq K] {S w : Nat}

/-! ## Value assignments -/

def zeroW (w : Nat) : Word w := ⟨0, Nat.two_pow_pos w⟩

/-- All assignments of `w`-bit values to the keys of `L`, zero elsewhere. -/
def allVals (w : Nat) : List K → List (K → Word w)
  | [] => [fun _ => zeroW w]
  | x :: L => (rng (2 ^ w)).flatMap fun v => (allVals w L).map fun f y => if y = x then v else f y

theorem length_rng : ∀ S : Nat, (rng S).length = S
  | 0 => rfl
  | S + 1 => by simp [rng, length_rng S]

theorem allVals_zero : ∀ (L : List K) (f : K → Word w), f ∈ allVals w L → ∀ y, y ∉ L → f y = zeroW w
  | [], f, h, y, _ => by simp [allVals] at h; subst h; rfl
  | x :: L, f, h, y, hy => by
    simp only [allVals, List.mem_flatMap, List.mem_map] at h
    obtain ⟨v, _, g, hg, rfl⟩ := h
    have hyx : y ≠ x := fun e => hy (e ▸ List.mem_cons_self ..)
    simp only [hyx, ↓reduceIte]
    exact allVals_zero L g hg y (fun m => hy (List.mem_cons_of_mem _ m))

theorem length_allVals : ∀ L : List K, (allVals w L).length = (2 ^ w) ^ L.length
  | [] => by simp [allVals]
  | x :: L => by
    simp only [allVals]
    rw [length_flatMap_const _ ((2 ^ w) ^ L.length) _ (fun v _ => by
      rw [List.length_map, length_allVals L]), length_rng, List.length_cons, Nat.pow_succ,
      Nat.mul_comm]

theorem allVals_ext (L : List K) (f g : K → Word w) (hf : f ∈ allVals w L) (hg : g ∈ allVals w L)
    (h : ∀ y ∈ L, f y = g y) : f = g := by
  funext y
  by_cases hy : y ∈ L
  · exact h y hy
  · rw [allVals_zero L f hf y hy, allVals_zero L g hg y hy]

theorem nodup_map_on {α β : Type} (f : α → β) : ∀ l : List α,
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → l.Nodup → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: l, hf, hnd => by
    have hl := List.nodup_cons.mp hnd
    simp only [List.map_cons]
    refine List.nodup_cons.mpr ⟨fun m => ?_, nodup_map_on f l
      (fun b hb c hc => hf b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)) hl.2⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.mp m
    exact hl.1 (hf b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) e ▸ hb)

theorem nodup_allVals : ∀ L : List K, L.Nodup → (allVals w L).Nodup
  | [], _ => by simp [allVals]
  | x :: L, hnd => by
    have hl := List.nodup_cons.mp hnd
    simp only [allVals]
    apply nodup_flatMap _ _ (nodup_rng _)
    · intro v _
      apply nodup_map_on _ _ _ (nodup_allVals L hl.2)
      intro f hf g hg e
      apply allVals_ext L f g hf hg
      intro y hy
      have hyx : y ≠ x := fun h => hl.1 (h ▸ hy)
      have := congrFun e y
      simp only [hyx, ↓reduceIte] at this
      exact this
    · intro v _ v' _ hvv F hF hF'
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hF
      obtain ⟨g, _, e⟩ := List.mem_map.mp hF'
      have := congrFun e x
      simp at this
      exact hvv this.symm

end Fam

namespace Fam
open Cnt TwoProbe

variable {K : Type} [DecidableEq K]

theorem subs_nodup_mem {α : Type} : ∀ (k : Nat) (l : List α), l.Nodup → ∀ s, s ∈ subs k l → s.Nodup
  | 0, l, _, s, h => by simp [subs] at h; subst h; simp
  | k + 1, [], _, s, h => by simp [subs] at h
  | k + 1, a :: l, hnd, s, h => by
    have hl := List.nodup_cons.mp hnd
    simp only [subs, List.mem_append, List.mem_map] at h
    rcases h with ⟨s0, hs0, rfl⟩ | h
    · exact List.nodup_cons.mpr ⟨fun m => hl.1 ((subs_props k l s0 hs0).2 a m),
        subs_nodup_mem k l hl.2 s0 hs0⟩
    · exact subs_nodup_mem (k + 1) l hl.2 s h

/-! ## Selections: in each chunk, nothing or `m` keys; `g` chunks are used -/

def keysOf : List (Option (List K)) → List K
  | [] => []
  | none :: r => keysOf r
  | some s :: r => s ++ keysOf r

def sels (m : Nat) : Nat → List (List K) → List (List (Option (List K)))
  | 0, [] => [[]]
  | _ + 1, [] => []
  | g, ch :: rest => (sels m g rest).map (none :: ·) ++
      (match g with
       | 0 => []
       | g + 1 => (subs m ch).flatMap fun s => (sels m g rest).map (some s :: ·))

theorem mem_sels (m g : Nat) (ch : List K) (rest : List (List K)) (sel : List (Option (List K))) :
    sel ∈ sels m g (ch :: rest) ↔ (∃ r ∈ sels m g rest, sel = none :: r) ∨
      (∃ g', g = g' + 1 ∧ ∃ s ∈ subs m ch, ∃ r ∈ sels m g' rest, sel = some s :: r) := by
  cases g with
  | zero => simp [sels]; constructor <;> (rintro ⟨r, h, rfl⟩; exact ⟨r, h, rfl⟩)
  | succ g =>
    simp only [sels, List.mem_append, List.mem_map, List.mem_flatMap]
    constructor
    · rintro (⟨r, h, rfl⟩ | ⟨s, hs, r, hr, rfl⟩)
      · exact Or.inl ⟨r, h, rfl⟩
      · exact Or.inr ⟨g, rfl, s, hs, r, hr, rfl⟩
    · rintro (⟨r, h, rfl⟩ | ⟨g', e, s, hs, r, hr, rfl⟩)
      · exact Or.inl ⟨r, h, rfl⟩
      · cases e; exact Or.inr ⟨s, hs, r, hr, rfl⟩

theorem length_sels (m t : Nat) : ∀ (g : Nat) (chunks : List (List K)),
    (∀ ch ∈ chunks, ch.length = t) →
    (sels m g chunks).length = binom chunks.length g * binom t m ^ g
  | 0, [], _ => by simp [sels, binom]
  | g + 1, [], _ => by simp [sels, binom]
  | 0, ch :: rest, h => by
    simp only [sels, List.length_append, List.length_map, List.length_nil, Nat.add_zero]
    rw [length_sels m t 0 rest (fun c hc => h c (List.mem_cons_of_mem _ hc))]
    simp [binom]
  | g + 1, ch :: rest, h => by
    simp only [sels, List.length_append, List.length_map]
    have hr := fun c hc => h c (List.mem_cons_of_mem _ hc)
    rw [length_flatMap_const _ (binom rest.length g * binom t m ^ g) _
      (fun s _ => by rw [List.length_map, length_sels m t g rest hr]),
      length_sels m t (g + 1) rest hr, length_subs, h ch (List.mem_cons_self ..)]
    simp only [List.length_cons, binom, Nat.pow_succ]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    simp only [Nat.mul_add, Nat.add_mul]
    omega

end Fam

namespace Fam
open Cnt TwoProbe

variable {K : Type} [DecidableEq K]

theorem sel_keys (m : Nat) : ∀ (g : Nat) (chunks : List (List K)) (sel : List (Option (List K))),
    sel ∈ sels m g chunks →
    (keysOf sel).length = g * m ∧ ∀ x ∈ keysOf sel, ∃ ch ∈ chunks, x ∈ ch
  | 0, [], sel, h => by simp [sels] at h; subst h; simp [keysOf]
  | g + 1, [], sel, h => by simp [sels] at h
  | g, ch :: rest, sel, h => by
    rcases (mem_sels m g ch rest sel).mp h with ⟨r, hr, rfl⟩ | ⟨g', rfl, s, hs, r, hr, rfl⟩
    · obtain ⟨h1, h2⟩ := sel_keys m g rest r hr
      refine ⟨h1, fun x hx => ?_⟩
      obtain ⟨c, hc, hxc⟩ := h2 x hx
      exact ⟨c, List.mem_cons_of_mem _ hc, hxc⟩
    · obtain ⟨h1, h2⟩ := sel_keys m g' rest r hr
      obtain ⟨s1, s2⟩ := subs_props m ch s hs
      refine ⟨?_, fun x hx => ?_⟩
      · simp only [keysOf, List.length_append, h1, s1, Nat.succ_mul]; omega
      · simp only [keysOf, List.mem_append] at hx
        rcases hx with hx | hx
        · exact ⟨ch, List.mem_cons_self .., s2 x hx⟩
        · obtain ⟨c, hc, hxc⟩ := h2 x hx
          exact ⟨c, List.mem_cons_of_mem _ hc, hxc⟩

/-- Chunks: duplicate-free and pairwise disjoint. -/
def Good (chunks : List (List K)) : Prop :=
  (∀ ch ∈ chunks, ch.Nodup) ∧ chunks.Pairwise (fun c c' => ∀ x ∈ c, x ∉ c')

theorem Good.tail {ch : List K} {rest : List (List K)} (h : Good (ch :: rest)) : Good rest :=
  ⟨fun c hc => h.1 c (List.mem_cons_of_mem _ hc), (List.pairwise_cons.mp h.2).2⟩

theorem Good.disj {ch : List K} {rest : List (List K)} (h : Good (ch :: rest)) :
    ∀ c ∈ rest, ∀ x ∈ ch, x ∉ c :=
  (List.pairwise_cons.mp h.2).1

theorem sel_nodup (m : Nat) : ∀ (g : Nat) (chunks : List (List K)) (sel : List (Option (List K))),
    Good chunks → sel ∈ sels m g chunks → (keysOf sel).Nodup
  | 0, [], sel, _, h => by simp [sels] at h; subst h; simp [keysOf]
  | g + 1, [], sel, _, h => by simp [sels] at h
  | g, ch :: rest, sel, hg, h => by
    rcases (mem_sels m g ch rest sel).mp h with ⟨r, hr, rfl⟩ | ⟨g', rfl, s, hs, r, hr, rfl⟩
    · exact sel_nodup m g rest r hg.tail hr
    · simp only [keysOf]
      refine nodup_append_iff (subs_nodup_mem m ch (hg.1 ch (List.mem_cons_self ..)) s hs)
        (sel_nodup m g' rest r hg.tail hr) ?_
      intro x hx y hy e
      subst e
      obtain ⟨c, hc, hxc⟩ := (sel_keys m g' rest r hr).2 x hy
      exact hg.disj c hc x ((subs_props m ch s hs).2 x hx) hxc

variable {S : Nat}

/-- First cells of the chosen chunks. -/
def heads (a : K → Fin S) : List (Option (List K)) → List (Fin S)
  | [] => []
  | none :: r => heads a r
  | some [] :: r => heads a r
  | some (x :: _) :: r => a x :: heads a r

theorem heads_props (a : K → Fin S) (m : Nat) : ∀ (g : Nat) (chunks : List (List K))
    (sel : List (Option (List K))), (∀ ch ∈ chunks, ∀ x ∈ ch, ∀ y ∈ ch, a x = a y) →
    sel ∈ sels m g chunks → (heads a sel).length ≤ g ∧ ∀ x ∈ keysOf sel, a x ∈ heads a sel
  | 0, [], sel, _, h => by simp [sels] at h; subst h; simp [heads, keysOf]
  | g + 1, [], sel, _, h => by simp [sels] at h
  | g, ch :: rest, sel, hb, h => by
    have hbr := fun c hc => hb c (List.mem_cons_of_mem _ hc)
    rcases (mem_sels m g ch rest sel).mp h with ⟨r, hr, rfl⟩ | ⟨g', rfl, s, hs, r, hr, rfl⟩
    · exact heads_props a m g rest r hbr hr
    · obtain ⟨h1, h2⟩ := heads_props a m g' rest r hbr hr
      have hsc := (subs_props m ch s hs).2
      cases s with
      | nil =>
        refine ⟨by simp only [heads]; omega, fun x hx => ?_⟩
        simp only [keysOf, List.nil_append] at hx
        simpa [heads] using h2 x hx
      | cons y s =>
        refine ⟨by simp only [heads, List.length_cons]; omega, fun x hx => ?_⟩
        simp only [keysOf, List.mem_append] at hx
        simp only [heads, List.mem_cons]
        rcases hx with hx | hx
        · exact Or.inl (hb ch (List.mem_cons_self ..) x (hsc x hx) y (hsc y (List.mem_cons_self ..)))
        · exact Or.inr (h2 x hx)

end Fam

namespace Fam
open Cnt TwoProbe

variable {K : Type} [DecidableEq K]

theorem keys_not_in_head (m g : Nat) (ch : List K) (rest : List (List K)) (hg : Good (ch :: rest))
    (r : List (Option (List K))) (hr : r ∈ sels m g rest) : ∀ x ∈ keysOf r, x ∉ ch := by
  intro x hx hxc
  obtain ⟨c, hc, hxc'⟩ := (sel_keys m g rest r hr).2 x hx
  exact hg.disj c hc x hxc hxc'

/-- A selection is determined by the set of its keys (when `m ≥ 1`). -/
theorem sels_ext (m : Nat) (hm : 1 ≤ m) : ∀ (g : Nat) (chunks : List (List K))
    (sel sel' : List (Option (List K))), Good chunks → sel ∈ sels m g chunks →
    sel' ∈ sels m g chunks → (∀ x, x ∈ keysOf sel ↔ x ∈ keysOf sel') → sel = sel'
  | 0, [], sel, sel', _, h, h', _ => by simp [sels] at h h'; rw [h, h']
  | g + 1, [], sel, _, _, h, _, _ => by simp [sels] at h
  | g, ch :: rest, sel, sel', hg, h, h', e => by
    rcases (mem_sels m g ch rest sel).mp h with ⟨r, hr, rfl⟩ | ⟨g1, rfl, s, hs, r, hr, rfl⟩ <;>
    rcases (mem_sels m _ ch rest sel').mp h' with ⟨r', hr', rfl⟩ | ⟨g2, e2, s', hs', r', hr', rfl⟩
    · simp only [keysOf] at e
      rw [sels_ext m hm g rest r r' hg.tail hr hr' e]
    · -- the second selection uses `ch`, the first does not
      obtain ⟨l1, l2⟩ := subs_props m ch s' hs'
      cases s' with
      | nil => simp at l1; omega
      | cons y s' =>
        have hy : y ∈ keysOf (some (y :: s') :: r') := by simp [keysOf]
        have := (e y).mpr hy
        simp only [keysOf] at this
        exact absurd (l2 y (List.mem_cons_self ..)) (keys_not_in_head m g ch rest hg r hr y this)
    · obtain ⟨l1, l2⟩ := subs_props m ch s hs
      cases s with
      | nil => simp at l1; omega
      | cons y s =>
        have hy : y ∈ keysOf (some (y :: s) :: r) := by simp [keysOf]
        have := (e y).mp hy
        simp only [keysOf] at this
        exact absurd (l2 y (List.mem_cons_self ..)) (keys_not_in_head m (g1 + 1) ch rest hg r' hr' y this)
    · cases e2
      have nr := keys_not_in_head m g1 ch rest hg r hr
      have nr' := keys_not_in_head m g1 ch rest hg r' hr'
      have sc := (subs_props m ch s hs).2
      have sc' := (subs_props m ch s' hs').2
      simp only [keysOf, List.mem_append] at e
      have es : s = s' := subs_ext m ch (hg.1 ch (List.mem_cons_self ..)) s s' hs hs' (fun x => by
        constructor
        · intro hx
          rcases (e x).mp (Or.inl hx) with h1 | h1
          · exact h1
          · exact absurd (sc x hx) (nr' x h1)
        · intro hx
          rcases (e x).mpr (Or.inl hx) with h1 | h1
          · exact h1
          · exact absurd (sc' x hx) (nr x h1))
      subst es
      have er : r = r' := sels_ext m hm g1 rest r r' hg.tail hr hr' (fun x => by
        constructor
        · intro hx
          rcases (e x).mp (Or.inr hx) with h1 | h1
          · exact absurd (sc x h1) (nr x hx)
          · exact h1
        · intro hx
          rcases (e x).mpr (Or.inr hx) with h1 | h1
          · exact absurd (sc x h1) (nr' x hx)
          · exact h1)
      rw [er]

theorem nodup_sels (m : Nat) : ∀ (g : Nat) (chunks : List (List K)), Good chunks →
    (sels m g chunks).Nodup
  | 0, [], _ => by simp [sels]
  | g + 1, [], _ => by simp [sels]
  | g, ch :: rest, hg => by
    have ih := fun g' => nodup_sels m g' rest hg.tail
    have hpart : ((sels m g rest).map (none :: ·)).Nodup :=
      nodup_map_of_inj _ (fun _ _ e => (List.cons.inj e).2) (ih g)
    cases g with
    | zero => simpa [sels] using hpart
    | succ g =>
      simp only [sels]
      refine nodup_append_iff hpart ?_ ?_
      · apply nodup_flatMap _ _ (nodup_subs m ch (hg.1 ch (List.mem_cons_self ..)))
        · intro s _
          exact nodup_map_of_inj _ (fun _ _ e => (List.cons.inj e).2) (ih g)
        · intro s _ s' _ hss x hx hx'
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
          obtain ⟨r', _, e⟩ := List.mem_map.mp hx'
          exact hss (Option.some.inj (List.cons.inj e).1).symm
      · intro a ha b hb e
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨s, _, hb⟩ := List.mem_flatMap.mp hb
        obtain ⟨r', _, rfl⟩ := List.mem_map.mp hb
        simp at e

end Fam

namespace Fam
open Cnt TwoProbe

variable {K : Type} [DecidableEq K] {S w : Nat}

/-- The input with keys `L` and values `f` on `L`. -/
def mkIn (w : Nat) (L : List K) (f : K → Word w) : Input K w :=
  ⟨fun x => x ∈ L, fun y => if y ∈ L then f y else zeroW w, by intro x hx; simp [hx, zeroW]⟩

/-- The hard family: `g` chunks, `m` keys in each chosen chunk, any `w`-bit values. -/
def family (w m g : Nat) (chunks : List (List K)) : List (Input K w) :=
  (sels m g chunks).flatMap fun sel => (allVals w (keysOf sel)).map (mkIn w (keysOf sel))

theorem length_family (w m g t : Nat) (chunks : List (List K)) (hlen : ∀ ch ∈ chunks, ch.length = t) :
    (family w m g chunks).length = binom chunks.length g * binom t m ^ g * (2 ^ w) ^ (g * m) := by
  unfold family
  rw [length_flatMap_const _ ((2 ^ w) ^ (g * m)) _ (fun sel hs => by
    rw [List.length_map, length_allVals, (sel_keys m g chunks sel hs).1]),
    length_sels m t g chunks hlen]

theorem mkIn_keys {L L' : List K} {f f' : K → Word w} (e : mkIn w L f = mkIn w L' f') :
    ∀ x, x ∈ L ↔ x ∈ L' := fun x => Iff.of_eq (congrFun (congrArg Input.X e) x)

theorem nodup_family (w m g : Nat) (hm : 1 ≤ m) (chunks : List (List K)) (hg : Good chunks) :
    (family w m g chunks).Nodup := by
  unfold family
  apply nodup_flatMap _ _ (nodup_sels m g chunks hg)
  · intro sel hs
    apply nodup_map_on _ _ _ (nodup_allVals _ (sel_nodup m g chunks sel hg hs))
    intro f hf f' hf' e
    apply allVals_ext _ f f' hf hf'
    intro y hy
    have := congrFun (congrArg Input.φ e) y
    simp only [mkIn, hy, ↓reduceIte] at this
    exact this
  · intro sel hs sel' hs' hne p hp hp'
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨f', _, e⟩ := List.mem_map.mp hp'
    exact hne (sels_ext m hm g chunks sel sel' hg hs hs' (fun x => (mkIn_keys e x).symm))

/-- **No two-probe dictionary, counting form.** Let `chunks` be pairwise disjoint lists of
`t` distinct keys, each inside one bucket (all its keys have the same first cell). If
`P(2^w, S, g) · P(2^w, S, g·m) < C(#chunks, g) · C(t, m)^g · 2^{w·g·m}`, then some set of
`g·m` keys with some values has no memory on which every lookup answers correctly in two
probes. -/
theorem no_two_probe_chunks (D : Scheme K S w) (chunks : List (List K)) (t m g : Nat)
    (hm : 1 ≤ m) (hg : Good chunks) (hlen : ∀ ch ∈ chunks, ch.length = t)
    (hbucket : ∀ ch ∈ chunks, ∀ x ∈ ch, ∀ y ∈ ch, D.a x = D.a y)
    (hlt : P (2 ^ w) S g * P (2 ^ w) S (g * m) <
      binom chunks.length g * binom t m ^ g * (2 ^ w) ^ (g * m)) :
    ∃ L : List K, L.length = g * m ∧ L.Nodup ∧ ∃ φ : K → Word w,
      ¬ ∃ M : Mem S w, D.Correct M (fun x => x ∈ L) φ := by
  apply Classical.byContradiction
  intro hall
  apply no_two_probe_count D (family w m g chunks) (nodup_family w m g hm chunks hg) g (g * m)
  · intro p hp
    obtain ⟨sel, hs, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨h1, h2⟩ := heads_props D.a m g chunks sel hbucket hs
    exact ⟨keysOf sel, fun x hx => hx, by rw [(sel_keys m g chunks sel hs).1]; exact Nat.le_refl _,
      heads D.a sel, h1, h2⟩
  · rw [length_family w m g t chunks hlen]; exact hlt
  · intro p hp
    obtain ⟨sel, hs, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hp
    apply Classical.byContradiction
    intro hno
    exact hall ⟨keysOf sel, (sel_keys m g chunks sel hs).1, sel_nodup m g chunks sel hg hs,
      (mkIn w (keysOf sel) f).φ, hno⟩

end Fam

/-! The counting hypothesis can hold: with `w = 1`, `S = 2`, four chunks of eight keys,
one chunk used and two keys in it, `5 · 9 = 45 < 4 · 28 · 4 = 448`. -/
example : Cnt.P (2 ^ 1) 2 1 * Cnt.P (2 ^ 1) 2 (1 * 2) < Fam.binom 4 1 * Fam.binom 8 2 ^ 1 * (2 ^ 1) ^ (1 * 2) := by
  decide
