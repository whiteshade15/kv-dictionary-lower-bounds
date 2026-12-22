/-!
# Key-value dictionaries inherit the membership lower bounds

Conditional formalization of an elementary remark on
S. Yingchareonthawornchai and G. Zuzic, *Constant-Time Dynamic Dictionaries Need
Randomness*, arXiv:2612.15100v1 (Theorems 1.1, 1.2 and 1.3(a)).

The authors' Lean development (built on cslib-frontier commit 50d84f40) is not public, so the
three membership theorems enter here as hypotheses. What is proved is the reduction:
a deterministic key-value dictionary `D` gives the membership structure
`insert x := D.insert x v₀`, `lookup x := (D.lookup x).isSome`, on the same cells, with
the same probes and the same cell changes on every input. Hence every lower bound of the
shapes used by Theorems 1.1, 1.2 and 1.3(a) transfers to key-value dictionaries with the
same parameters and the same constants. A structure that also supports deletions is
covered as well, because the hard sequences use none.

Only Lean core is used.
-/

namespace KVReduction

/-! ## Cell-probe model -/

/-- A word of `w` bits. -/
abbrev Word (w : Nat) := Fin (2 ^ w)

/-- A memory of `S` cells of `w` bits. -/
abbrev Mem (S w : Nat) := Fin S → Word w

/-- Set cell `i` to `v`. -/
def Mem.set {S w : Nat} (m : Mem S w) (i : Fin S) (v : Word w) : Mem S w :=
  fun j => if j = i then v else m j

/-- A deterministic operation: a decision tree that reads and writes cells and finally
returns an answer. Every inner node is one probe. -/
inductive Prog (S w : Nat) (α : Type) where
  | ret : α → Prog S w α
  | read : Fin S → (Word w → Prog S w α) → Prog S w α
  | write : Fin S → Word w → Prog S w α → Prog S w α

/-- Number of cells whose contents differ between two memories. An operation changes a cell
if its content after the operation differs from its content before (Section 2.1 of the
paper), so a cell that is overwritten and then restored does not count. -/
def Mem.changed {S w : Nat} (m m' : Mem S w) : Nat :=
  (List.finRange S).countP fun i => m i != m' i

/-- Outcome of running an operation: its answer, the new memory and the number of probes
(reads and writes). -/
structure Result (S w : Nat) (α : Type) where
  out : α
  mem : Mem S w
  probes : Nat

/-- Execution of a decision tree on a memory. -/
def Prog.run {S w : Nat} {α : Type} : Prog S w α → Mem S w → Result S w α
  | .ret a, m => ⟨a, m, 0⟩
  | .read i k, m =>
      let r := (k (m i)).run m
      ⟨r.out, r.mem, r.probes + 1⟩
  | .write i v p, m =>
      let r := p.run (m.set i v)
      ⟨r.out, r.mem, r.probes + 1⟩

/-- Post-processing of the answer at the leaves; the probes are unchanged. -/
def Prog.map {S w : Nat} {α β : Type} (f : α → β) : Prog S w α → Prog S w β
  | .ret a => .ret (f a)
  | .read i k => .read i (fun x => (k x).map f)
  | .write i v p => .write i v (p.map f)

/-- Mapping the answer changes neither the memory nor the probes. -/
theorem Prog.run_map {S w : Nat} {α β : Type} (f : α → β) (p : Prog S w α) (m : Mem S w) :
    (p.map f).run m =
      ⟨f (p.run m).out, (p.run m).mem, (p.run m).probes⟩ := by
  induction p generalizing m with
  | ret a => rfl
  | read i k ih => simp only [Prog.map, Prog.run, ih]
  | write i v p ih => simp only [Prog.map, Prog.run, ih]

/-! ## Operation sequences -/

/-- Operations of a membership structure. -/
inductive Op (w : Nat) where
  | ins : Word w → Op w
  | look : Word w → Op w

/-- Operations of a key-value dictionary. -/
inductive KVOp (w : Nat) (V : Type) where
  | ins : Word w → V → KVOp w V
  | look : Word w → KVOp w V

/-- Forget the values. -/
def KVOp.forget {w : Nat} {V : Type} : KVOp w V → Op w
  | .ins x _ => .ins x
  | .look x => .look x

/-- Insert every key with the fixed value `v₀`. -/
def Op.withValue {w : Nat} {V : Type} (v₀ : V) : Op w → KVOp w V
  | .ins x => .ins x v₀
  | .look x => .look x

theorem forget_withValue {w : Nat} {V : Type} (v₀ : V) (ops : List (Op w)) :
    (ops.map (Op.withValue v₀)).map KVOp.forget = ops := by
  induction ops with
  | nil => rfl
  | cons o ops ih => cases o <;> simp [Op.withValue, KVOp.forget, ih]

/-- Totals over a sequence: final memory, all probes, cells changed by each insertion
(before against after, summed over the insertions), and the answers of the lookups in order. -/
structure SeqResult (S w : Nat) (β : Type) where
  mem : Mem S w
  probes : Nat
  insChanges : Nat
  answers : List β

/-! ## Structures -/

/-- A deterministic membership structure. `init` is the empty structure (free
preprocessing). -/
structure MemStruct (S w : Nat) where
  init : Mem S w
  insert : Word w → Prog S w Unit
  lookup : Word w → Prog S w Bool

/-- A deterministic key-value dictionary with values in `V`. -/
structure KVStruct (S w : Nat) (V : Type) where
  init : Mem S w
  insert : Word w → V → Prog S w Unit
  lookup : Word w → Prog S w (Option V)

/-- A key-value dictionary that also supports deletions. -/
structure KVDelStruct (S w : Nat) (V : Type) extends KVStruct S w V where
  delete : Word w → Prog S w Unit

def MemStruct.runSeq {S w : Nat} (M : MemStruct S w) :
    List (Op w) → Mem S w → SeqResult S w Bool
  | [], m => ⟨m, 0, 0, []⟩
  | .ins x :: ops, m =>
      let r := (M.insert x).run m
      let s := M.runSeq ops r.mem
      ⟨s.mem, r.probes + s.probes, m.changed r.mem + s.insChanges, s.answers⟩
  | .look x :: ops, m =>
      let r := (M.lookup x).run m
      let s := M.runSeq ops r.mem
      ⟨s.mem, r.probes + s.probes, s.insChanges, r.out :: s.answers⟩

def KVStruct.runSeq {S w : Nat} {V : Type} (D : KVStruct S w V) :
    List (KVOp w V) → Mem S w → SeqResult S w (Option V)
  | [], m => ⟨m, 0, 0, []⟩
  | .ins x v :: ops, m =>
      let r := (D.insert x v).run m
      let s := D.runSeq ops r.mem
      ⟨s.mem, r.probes + s.probes, m.changed r.mem + s.insChanges, s.answers⟩
  | .look x :: ops, m =>
      let r := (D.lookup x).run m
      let s := D.runSeq ops r.mem
      ⟨s.mem, r.probes + s.probes, s.insChanges, r.out :: s.answers⟩

/-! ## Specifications -/

/-- Correct membership answers: a lookup answers whether its key was inserted before. -/
def specMem {w : Nat} : List (Op w) → List (Word w) → List Bool
  | [], _ => []
  | .ins x :: ops, s => specMem ops (x :: s)
  | .look x :: ops, s => s.contains x :: specMem ops s

/-- Value stored for `x`: the most recent insertion, or `none`. -/
def kvFind {w : Nat} {V : Type} (x : Word w) : List (Word w × V) → Option V
  | [] => none
  | (y, v) :: t => if y = x then some v else kvFind x t

/-- Correct key-value answers. -/
def specKV {w : Nat} {V : Type} : List (KVOp w V) → List (Word w × V) → List (Option V)
  | [], _ => []
  | .ins x v :: ops, s => specKV ops ((x, v) :: s)
  | .look x :: ops, s => kvFind x s :: specKV ops s

/-- Correct on every admissible sequence (e.g. at most `N` insertions, all
distinct), starting from the empty structure. -/
def MemStruct.CorrectOn {S w : Nat} (M : MemStruct S w) (Adm : List (Op w) → Prop) : Prop :=
  ∀ ops, Adm ops → (M.runSeq ops M.init).answers = specMem ops []

/-- Same for key-value dictionaries: correct on every sequence whose shape (values
forgotten) is admissible, with any values. -/
def KVStruct.CorrectOn {S w : Nat} {V : Type} (D : KVStruct S w V)
    (Adm : List (Op w) → Prop) : Prop :=
  ∀ ops : List (KVOp w V), Adm (ops.map KVOp.forget) →
    (D.runSeq ops D.init).answers = specKV ops []

/-! ## The reduction -/

/-- The membership structure obtained from a key-value dictionary. -/
def KVStruct.toMem {S w : Nat} {V : Type} (D : KVStruct S w V) (v₀ : V) : MemStruct S w where
  init := D.init
  insert x := D.insert x v₀
  lookup x := (D.lookup x).map Option.isSome

/-- Same memory, same probes, same cell changes; the answers are the `isSome` of the
key-value answers. -/
theorem toMem_runSeq {S w : Nat} {V : Type} (D : KVStruct S w V) (v₀ : V)
    (ops : List (Op w)) (m : Mem S w) :
    (D.toMem v₀).runSeq ops m =
      let s := D.runSeq (ops.map (Op.withValue v₀)) m
      ⟨s.mem, s.probes, s.insChanges, s.answers.map Option.isSome⟩ := by
  induction ops generalizing m with
  | nil => rfl
  | cons o ops ih =>
    cases o with
    | ins x =>
      simp only [List.map, Op.withValue, MemStruct.runSeq, KVStruct.runSeq]
      rw [ih]
      rfl
    | look x =>
      simp only [List.map, Op.withValue, MemStruct.runSeq, KVStruct.runSeq]
      rw [ih]
      simp only [KVStruct.toMem, Prog.run_map]

theorem kvFind_isSome {w : Nat} {V : Type} (v₀ : V) (x : Word w) (s : List (Word w)) :
    (kvFind x (s.map fun y => (y, v₀))).isSome = s.contains x := by
  induction s with
  | nil => rfl
  | cons y t ih =>
    simp only [List.map, kvFind, List.contains_cons]
    by_cases h : y = x
    · subst h; simp
    · have h2 : ¬ x = y := fun e => h e.symm
      simp [h, h2, ih]

theorem specKV_isSome {w : Nat} {V : Type} (v₀ : V) (ops : List (Op w)) (s : List (Word w)) :
    (specKV (ops.map (Op.withValue v₀)) (s.map fun y => (y, v₀))).map Option.isSome =
      specMem ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons o ops ih =>
    cases o with
    | ins x =>
      have := ih (x :: s)
      simpa [Op.withValue, specKV, specMem] using this
    | look x =>
      simp only [List.map, Op.withValue, specKV, specMem, List.map_cons, ih,
        kvFind_isSome]

/-- A correct key-value dictionary gives a correct membership structure. -/
theorem toMem_correct {S w : Nat} {V : Type} (D : KVStruct S w V) (v₀ : V)
    (Adm : List (Op w) → Prop) (hD : D.CorrectOn Adm) : (D.toMem v₀).CorrectOn Adm := by
  intro ops hops
  have h := hD (ops.map (Op.withValue v₀)) (by rw [forget_withValue]; exact hops)
  rw [toMem_runSeq]
  change List.map Option.isSome (D.runSeq (ops.map (Op.withValue v₀)) D.init).answers = _
  rw [h]
  exact specKV_isSome v₀ ops []

/-- Every lookup makes at most `d` probes, from every memory. -/
def MemStruct.LookupDepth {S w : Nat} (M : MemStruct S w) (d : Nat) : Prop :=
  ∀ x m, ((M.lookup x).run m).probes ≤ d

def KVStruct.LookupDepth {S w : Nat} {V : Type} (D : KVStruct S w V) (d : Nat) : Prop :=
  ∀ x m, ((D.lookup x).run m).probes ≤ d

theorem toMem_lookupDepth {S w : Nat} {V : Type} (D : KVStruct S w V) (v₀ : V) (d : Nat)
    (h : D.LookupDepth d) : (D.toMem v₀).LookupDepth d := by
  intro x m
  simp only [KVStruct.toMem, Prog.run_map]
  exact h x m

/-! ## Lower-bound shapes

A bound is a predicate `Big` on the cost (for instance `B ≤ ·`, or `N ^ (q + 1) ≤ (·) ^ q`
for a bound `N ^ (1 + 1/q)`). -/

/-- Shape of Theorems 1.1 and 1.3(a) for fixed parameters: every correct structure on
`S` cells of `w` bits has a hard sequence whose total number of probes is `Big`. -/
def MemProbeLB (S w : Nat) (Adm Hard : List (Op w) → Prop) (Big : Nat → Prop) : Prop :=
  ∀ M : MemStruct S w, M.CorrectOn Adm →
    ∃ ops, Hard ops ∧ Big (M.runSeq ops M.init).probes

def KVProbeLB (S w : Nat) (V : Type) (Adm Hard : List (Op w) → Prop)
    (Big : Nat → Prop) : Prop :=
  ∀ D : KVStruct S w V, D.CorrectOn Adm →
    ∃ ops : List (KVOp w V), Hard (ops.map KVOp.forget) ∧ Big (D.runSeq ops D.init).probes

/-- Shape of Theorem 1.2 for fixed parameters: with lookups of at most `d` probes, some
hard sequence makes the insertions change cells a `Big` number of times. -/
def MemChangeLB (S w d : Nat) (Adm Hard : List (Op w) → Prop) (Big : Nat → Prop) : Prop :=
  ∀ M : MemStruct S w, M.CorrectOn Adm → M.LookupDepth d →
    ∃ ops, Hard ops ∧ Big (M.runSeq ops M.init).insChanges

def KVChangeLB (S w d : Nat) (V : Type) (Adm Hard : List (Op w) → Prop)
    (Big : Nat → Prop) : Prop :=
  ∀ D : KVStruct S w V, D.CorrectOn Adm → D.LookupDepth d →
    ∃ ops : List (KVOp w V), Hard (ops.map KVOp.forget) ∧
      Big (D.runSeq ops D.init).insChanges

/-- Pointwise transfer of a probe bound. The hard key-value sequence is the hard
membership sequence with every value equal to `v₀`. -/
theorem kvProbeLB_of_memProbeLB {S w : Nat} {V : Type} (v₀ : V)
    {Adm Hard : List (Op w) → Prop} {Big : Nat → Prop} (h : MemProbeLB S w Adm Hard Big) :
    KVProbeLB S w V Adm Hard Big := by
  intro D hD
  obtain ⟨ops, hard, hB⟩ := h (D.toMem v₀) (toMem_correct D v₀ Adm hD)
  refine ⟨ops.map (Op.withValue v₀), by rw [forget_withValue]; exact hard, ?_⟩
  rw [toMem_runSeq] at hB
  exact hB

/-- Pointwise transfer of a cell-change bound. -/
theorem kvChangeLB_of_memChangeLB {S w d : Nat} {V : Type} (v₀ : V)
    {Adm Hard : List (Op w) → Prop} {Big : Nat → Prop} (h : MemChangeLB S w d Adm Hard Big) :
    KVChangeLB S w d V Adm Hard Big := by
  intro D hD hd
  obtain ⟨ops, hard, hB⟩ :=
    h (D.toMem v₀) (toMem_correct D v₀ Adm hD) (toMem_lookupDepth D v₀ d hd)
  refine ⟨ops.map (Op.withValue v₀), by rw [forget_withValue]; exact hard, ?_⟩
  rw [toMem_runSeq] at hB
  exact hB

/-- A dictionary with deletions, correct on admissible sequences without deletions, meets
the same bound: the hard sequences never delete. -/
theorem kvDel_probeLB {S w : Nat} {V : Type} {Adm Hard : List (Op w) → Prop}
    {Big : Nat → Prop} (h : KVProbeLB S w V Adm Hard Big) (D : KVDelStruct S w V)
    (hD : D.toKVStruct.CorrectOn Adm) :
    ∃ ops : List (KVOp w V), Hard (ops.map KVOp.forget) ∧
      Big (D.toKVStruct.runSeq ops D.init).probes :=
  h D.toKVStruct hD

/-! ## The parameters of the paper -/

/-- `⌊log_b n⌋` (with value `0` when `b ≤ 1`). -/
def nlog (b n : Nat) : Nat :=
  if h : 1 < b ∧ b ≤ n then 1 + nlog b (n / b) else 0
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) h.1

/-- `⌈log₂ N⌉`. -/
def clog2 (N : Nat) : Nat := if N ≤ 1 then 0 else Nat.log2 (N - 1) + 1

/-- Word length of Theorems 1.1 and 1.2: `w = 2⌈log₂ N⌉`. -/
def wQuad (N : Nat) : Nat := 2 * clog2 N

/-- Number of insertions in a sequence. -/
def insCount {w : Nat} : List (Op w) → Nat
  | [] => 0
  | .ins _ :: ops => insCount ops + 1
  | .look _ :: ops => insCount ops

/-- Inserted keys, in order. -/
def insKeys {w : Nat} : List (Op w) → List (Word w)
  | [] => []
  | .ins x :: ops => x :: insKeys ops
  | .look _ :: ops => insKeys ops

/-- Sequences a structure for `N` keys must answer correctly (Section 2.1 of the paper): at
most `N` insertions, all distinct. The number of lookups is not bounded. -/
def CapN {w : Nat} (N : Nat) (ops : List (Op w)) : Prop :=
  insCount ops ≤ N ∧ (insKeys ops).Nodup

/-- Hard sequences of Theorems 1.1 and 1.3(a): within capacity, and at most `2N`
operations. -/
def Hard2N {w : Nat} (N : Nat) (ops : List (Op w)) : Prop :=
  ops.length ≤ 2 * N ∧ CapN N ops

/-- Hard sequences of Theorem 1.2: at most `N` operations, all insertions, distinct. -/
def HardIns {w : Nat} (N : Nat) (ops : List (Op w)) : Prop :=
  ops.length ≤ N ∧ insCount ops = ops.length ∧ (insKeys ops).Nodup

/-- Hard sequences stay within the capacity on which structures are required to be correct. -/
theorem Hard2N.capN {w N : Nat} {ops : List (Op w)} (h : Hard2N N ops) : CapN N ops := h.2

theorem HardIns.capN {w N : Nat} {ops : List (Op w)} (h : HardIns N ops) : CapN N ops :=
  ⟨by rw [h.2.1]; exact h.1, h.2.2⟩

/-- Regression: three distinct insertions exceed the capacity `N = 2`. -/
example : ¬ Hard2N 2 [.ins (0 : Word 2), .ins 1, .ins 2] := by
  intro h; have := h.2.1; simp [insCount] at this

/-- Regression: writing `1` then `0` into a cell holding `0` changes no cell. -/
example : let m : Mem 1 1 := fun _ => 0
    let r := (Prog.write 0 1 (.write 0 0 (.ret ()))).run m
    r.probes = 2 ∧ m.changed r.mem = 0 := by decide

/-- `⌊log₂ log₂ log₂ N⌋`, up to the floors. -/
def lll (N : Nat) : Nat := Nat.log2 (Nat.log2 (Nat.log2 N))

/-- `⌊Φ⌋` with `Φ = log_w min(N, 2^w / N)`. -/
def phiFloor (N w : Nat) : Nat := nlog w (min N (2 ^ w / N))

/-! ## The three statements of the paper, and their key-value versions

Constants in `Ω(·)` are positive rationals `p / q`; `Ω(N f(N))` reads
`p * N * f N ≤ q * cost` for all large `N`. -/

/-- Theorem 1.1 (membership), as a proposition. -/
def Thm11 : Prop :=
  ∀ C : Nat, ∃ p q : Nat, 0 < p ∧ 0 < q ∧ ∃ N₀, ∀ N, N₀ ≤ N → ∀ S, S ≤ C * N →
    MemProbeLB S (wQuad N) (CapN N) (Hard2N N) (fun t => p * N * lll N ≤ q * t)

/-- Theorem 1.1 for key-value dictionaries, with any value type. -/
def Thm11KV : Prop :=
  ∀ C : Nat, ∃ p q : Nat, 0 < p ∧ 0 < q ∧ ∃ N₀, ∀ N, N₀ ≤ N → ∀ S, S ≤ C * N →
    ∀ (V : Type) (_ : V),
      KVProbeLB S (wQuad N) V (CapN N) (Hard2N N) (fun t => p * N * lll N ≤ q * t)

theorem thm11_kv (h : Thm11) : Thm11KV := by
  intro C
  obtain ⟨p, q, hp, hq, N₀, hc⟩ := h C
  exact ⟨p, q, hp, hq, N₀, fun N hN S hS V v₀ => kvProbeLB_of_memProbeLB v₀ (hc N hN S hS)⟩

/-- Theorem 1.2 (membership): `ε_d = 2^{-O(2^d)}` is `1 / q_d` with `q_d = 2^(a 2^d)`, and
`N^{1+ε_d} ≤ t` is written `N ^ (q_d + 1) ≤ t ^ q_d`. -/
def Thm12 : Prop :=
  ∃ a : Nat, ∀ C d : Nat, 1 ≤ d → ∃ N₀, ∀ N, N₀ ≤ N → ∀ S, S ≤ C * N →
    MemChangeLB S (wQuad N) d (CapN N) (HardIns N)
      (fun t => N ^ (2 ^ (a * 2 ^ d) + 1) ≤ t ^ 2 ^ (a * 2 ^ d))

def Thm12KV : Prop :=
  ∃ a : Nat, ∀ C d : Nat, 1 ≤ d → ∃ N₀, ∀ N, N₀ ≤ N → ∀ S, S ≤ C * N →
    ∀ (V : Type) (_ : V), KVChangeLB S (wQuad N) d V (CapN N) (HardIns N)
      (fun t => N ^ (2 ^ (a * 2 ^ d) + 1) ≤ t ^ 2 ^ (a * 2 ^ d))

theorem thm12_kv (h : Thm12) : Thm12KV := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun C d hd => ?_⟩
  obtain ⟨N₀, hc⟩ := ha C d hd
  exact ⟨N₀, fun N hN S hS V v₀ => kvChangeLB_of_memChangeLB v₀ (hc N hN S hS)⟩

/-- Theorem 1.3(a) (membership): `w ≥ log₂ N`, and `⌊Φ⌋ ≥ K` for a suitable constant
`K`; the bound is `Ω(N log log Φ)`. -/
def Thm13a : Prop :=
  ∀ C : Nat, ∃ K p q : Nat, 0 < p ∧ 0 < q ∧ ∀ N w, N ≤ 2 ^ w → K ≤ phiFloor N w →
    ∀ S, S ≤ C * N →
      MemProbeLB S w (CapN N) (Hard2N N)
        (fun t => p * N * Nat.log2 (Nat.log2 (phiFloor N w)) ≤ q * t)

def Thm13aKV : Prop :=
  ∀ C : Nat, ∃ K p q : Nat, 0 < p ∧ 0 < q ∧ ∀ N w, N ≤ 2 ^ w → K ≤ phiFloor N w →
    ∀ S, S ≤ C * N → ∀ (V : Type) (_ : V),
      KVProbeLB S w V (CapN N) (Hard2N N)
        (fun t => p * N * Nat.log2 (Nat.log2 (phiFloor N w)) ≤ q * t)

theorem thm13a_kv (h : Thm13a) : Thm13aKV := by
  intro C
  obtain ⟨K, p, q, hp, hq, hc⟩ := h C
  exact ⟨K, p, q, hp, hq, fun N w hNw hK S hS V v₀ =>
    kvProbeLB_of_memProbeLB v₀ (hc N w hNw hK S hS)⟩

/-! ## Non-vacuity: a correct key-value dictionary exists -/


variable (w : Nat)

def flagIdx (x : Word (w+1)) : Fin (2 * 2 ^ (w+1)) := ⟨x.val, by omega⟩
def valIdx (x : Word (w+1)) : Fin (2 * 2 ^ (w+1)) := ⟨2 ^ (w+1) + x.val, by omega⟩
def one : Word (w+1) := ⟨1, by have := Nat.two_pow_pos w; rw [Nat.pow_succ]; omega⟩
def zero : Word (w+1) := ⟨0, Nat.two_pow_pos (w+1)⟩

/-- Direct addressing: cell `x` is a presence flag, cell `2^(w+1) + x` the value. -/
def direct : KVStruct (2 * 2 ^ (w+1)) (w+1) (Word (w+1)) where
  init := fun _ => zero w
  insert x v := .write (flagIdx w x) (one w) (.write (valIdx w x) v (.ret ()))
  lookup x := .read (flagIdx w x) fun f =>
    if f = one w then .read (valIdx w x) fun v => .ret (some v) else .ret none

def Rep (m : Mem (2 * 2 ^ (w+1)) (w+1)) (s : List (Word (w+1) × Word (w+1))) : Prop :=
  ∀ x, kvFind x s = if m (flagIdx w x) = one w then some (m (valIdx w x)) else none

theorem rep_insert (m s x v) (h : Rep w m s) :
    Rep w ((m.set (flagIdx w x) (one w)).set (valIdx w x) v) ((x, v) :: s) := by
  intro y
  simp only [kvFind, Mem.set]
  have hfv : ∀ a b : Word (w+1), flagIdx w a ≠ valIdx w b := by
    intro a b e; have := congrArg Fin.val e; simp [flagIdx, valIdx] at this; omega
  by_cases hxy : x = y
  · subst hxy; simp [hfv]
  · have h1 : flagIdx w y ≠ flagIdx w x := by
      intro e; apply hxy; apply Fin.ext; have := congrArg Fin.val e
      simp [flagIdx] at this; omega
    have h2 : valIdx w y ≠ valIdx w x := by
      intro e; apply hxy; apply Fin.ext; have := congrArg Fin.val e
      simp [valIdx] at this; omega
    have h3 : valIdx w y ≠ flagIdx w x := fun e => hfv x y e.symm
    simp [hxy, hfv, h1, h2, h3, h y]

theorem direct_correct_all (ops : List (KVOp (w+1) (Word (w+1)))) :
    ∀ m s, Rep w m s → ((direct w).runSeq ops m).answers = specKV ops s := by
  induction ops with
  | nil => intro m s _; rfl
  | cons o ops ih =>
    intro m s h
    cases o with
    | ins x v =>
      simp only [KVStruct.runSeq, specKV, direct, Prog.run]
      exact ih _ _ (rep_insert w m s x v h)
    | look x =>
      have hmem : (((direct w).lookup x).run m).mem = m := by
        by_cases hf : m (flagIdx w x) = one w <;> simp [direct, Prog.run, hf]
      have hout : (((direct w).lookup x).run m).out = kvFind x s := by
        rw [h x]
        by_cases hf : m (flagIdx w x) = one w <;> simp [direct, Prog.run, hf]
      simp only [KVStruct.runSeq, specKV, hmem, hout, ih m s h]

/-- The direct dictionary is correct on every admissible set of sequences, so the
correctness hypothesis is satisfiable, and its membership image is correct too. -/
theorem direct_correctOn (Adm : List (Op (w+1)) → Prop) :
    (direct w).CorrectOn Adm ∧ ((direct w).toMem (zero w)).CorrectOn Adm := by
  have hc : (direct w).CorrectOn Adm := by
    intro ops _
    apply direct_correct_all
    intro x
    have : zero w ≠ one w := by
      intro e; have := congrArg Fin.val e; simp [zero, one] at this
    simp [kvFind, direct, this]
  exact ⟨hc, toMem_correct _ _ _ hc⟩


end KVReduction
