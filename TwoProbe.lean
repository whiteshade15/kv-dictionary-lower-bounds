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

Counting the admissible codes against the family (binomial estimates giving the threshold
`u < 90·w·S²/N`) is done on paper and is not formalized here.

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
