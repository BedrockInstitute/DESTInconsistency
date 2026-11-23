/-
Weak double extension set theory is inconsistent: the statement surface for Palomar.

This is the trusted part of DESTInconsistency.lean, verbatim: Part I (syntax, the two
readings, the axioms, asymmetry) and the statements of the three theorems of Part III,
here with `sorry` in place of the proofs.  Solution.lean proves them; `lake comparator`
checks that the statements agree and that the proofs use no axioms.
-/

module

@[expose] public section

namespace DEST

/-! ## Part I. Trusted part -/

/-- The two membership relations: `mem` is Holmes's ∈, `eps` is his ε. -/
inductive Side where
  | mem
  | eps

/-- A pair of opposite sides. -/
inductive Opp : Side → Side → Prop where
  | me : Opp .mem .eps
  | em : Opp .eps .mem

/-- Environment extension: the new variable is variable 0. -/
def cons {α : Type} {n : Nat} (x : α) (ρ : Fin n → α) : Fin (n + 1) → α
  | ⟨0, _⟩ => x
  | ⟨i + 1, h⟩ => ρ ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- The empty environment. -/
def nil {α : Type} : Fin 0 → α
  | ⟨_, h⟩ => absurd h (Nat.not_lt_zero _)

/-- First-order formulas with equality and ONE membership symbol
(Holmes's uniform, i.e. ε-free, formulas).  Variables are de Bruijn
indices `Fin n`; `all` and `ex` bind variable 0. -/
inductive Fm : Nat → Type where
  | mem : Fin n → Fin n → Fm n
  | eq  : Fin n → Fin n → Fm n
  | not : Fm n → Fm n
  | and : Fm n → Fm n → Fm n
  | or  : Fm n → Fm n → Fm n
  | imp : Fm n → Fm n → Fm n
  | all : Fm (n + 1) → Fm n
  | ex  : Fm (n + 1) → Fm n

/-- `Sat E s φ ρ`: φ read with its membership symbol as the relation `E s`,
equality as `=` on the carrier, quantifiers over the whole carrier.
`Sat E .mem φ` is Holmes's φ and `Sat E .eps φ` is his dual φ*. -/
def Sat {M : Type} (E : Side → M → M → Prop) (s : Side) :
    {n : Nat} → Fm n → (Fin n → M) → Prop
  | _, .mem i j, ρ => E s (ρ i) (ρ j)
  | _, .eq i j,  ρ => ρ i = ρ j
  | _, .not φ,   ρ => ¬ Sat E s φ ρ
  | _, .and φ ψ, ρ => Sat E s φ ρ ∧ Sat E s ψ ρ
  | _, .or φ ψ,  ρ => Sat E s φ ρ ∨ Sat E s ψ ρ
  | _, .imp φ ψ, ρ => Sat E s φ ρ → Sat E s ψ ρ
  | _, .all φ,   ρ => ∀ x : M, Sat E s φ (cons x ρ)
  | _, .ex φ,    ρ => ∃ x : M, Sat E s φ (cons x ρ)

/-- Holmes Definition 2.1.  `E .mem x a` is x ∈ a, `E .eps x a` is x ε a. -/
def Regular {M : Type} (E : Side → M → M → Prop) (a : M) : Prop :=
  ∀ x : M, E .mem x a ↔ E .eps x a

/-- COMP (Axiom 2.8).  Variable 0 of φ is the comprehension variable and ρ
assigns the parameters, all of which must be regular.  The direction is
crossed: the ε-face of A is φ, the ∈-face of A is φ*. -/
def Comp (M : Type) (E : Side → M → M → Prop) : Prop :=
  ∀ {k : Nat} (φ : Fm (k + 1)) (ρ : Fin k → M), (∀ i : Fin k, Regular E (ρ i)) →
    ∃ A : M, ∀ x : M,
      (E .eps x A ↔ Sat E .mem φ (cons x ρ)) ∧ (E .mem x A ↔ Sat E .eps φ (cons x ρ))

/-- DEST⁻ = ME (Axiom 2.2) + COMP. -/
structure DESTminus (M : Type) (E : Side → M → M → Prop) : Prop where
  ME : ∀ a b : M, (∀ x : M, E .mem x a ↔ E .eps x b) → a = b
  COMP : Comp M E

/-- DEST adds REG (Axiom 2.5): an object partially contained (Definition 2.4)
in an object with regular elements (Definition 2.3) is regular. -/
structure DEST (M : Type) (E : Side → M → M → Prop) : Prop where
  core : DESTminus M E
  REG : ∀ a b : M,
    ((∀ x : M, E .mem x a → E .mem x b) ∨ (∀ x : M, E .eps x a → E .eps x b)) →
    (∀ y : M, (E .mem y b ∨ E .eps y b) → Regular E y) →
    Regular E a

/-- P (with parameters ρ) is asymmetric from side c to side b:
(i) every c-P object is a b-P object; (ii) no b-P object has a b-member that
b-belongs to itself; (iii) some W with b-face {x | P^c x} and c-face
{x | P^b x} is a b-P object. -/
def Asymmetric {M : Type} (E : Side → M → M → Prop) {k : Nat}
    (P : Fm (k + 1)) (ρ : Fin k → M) (b c : Side) : Prop :=
  (∀ x : M, Sat E c P (cons x ρ) → Sat E b P (cons x ρ)) ∧
  (∀ x y : M, Sat E b P (cons x ρ) → E b y x → ¬ E b y y) ∧
  ∃ W : M, (∀ x : M, E b x W ↔ Sat E c P (cons x ρ)) ∧
           (∀ x : M, E c x W ↔ Sat E b P (cons x ρ)) ∧ Sat E b P (cons W ρ)

/-! ## Part III. The theorems -/

/-- Comprehension alone refutes every asymmetric formula.
No ME and no classical logic. -/
theorem diagonal (M : Type) (E : Side → M → M → Prop) (C : Comp M E)
    {k : Nat} (P : Fm (k + 1)) (ρ : Fin k → M)
    (rρ : ∀ i : Fin k, Regular E (ρ i))
    {b c : Side} (o : Opp b c) : ¬ Asymmetric E P ρ b c := by
  sorry

/-- Classical ME + COMP (DEST without REG) has no model.
Classical logic is the explicit hypothesis `dne`. -/
theorem inconsistent (M : Type) (E : Side → M → M → Prop)
    (dne : ∀ P : Prop, ¬¬P → P) (T : DESTminus M E) : False := by
  sorry

/-- Full DEST has no model. -/
theorem DEST_inconsistent (M : Type) (E : Side → M → M → Prop)
    (dne : ∀ P : Prop, ¬¬P → P) (T : DEST M E) : False := by
  sorry

end DEST
