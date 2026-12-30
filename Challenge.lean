module
public import Std

/-!
# The maximum error in Written on the Wall II, Problem 281

In each connected graph of order at least three let g be the total
domination number and m the matching number. For each vertex take
the independence number in its open neighborhood in the complement,
using complement adjacency. Let e be the minimum and f the number
of vertices attaining the minimum. The signed error is g-m-f.

This file specifies the comparison targets. Solution is independent.
-/
@[expose] public section
namespace MaxInd
variable {V : Type}

/-- A natural-number contribution which is zero outside its support. -/
noncomputable def gate (p : Prop) (a : Nat) : Nat := by
  classical
  exact if p then a else 0

/-- Sum over the original enumeration, in list order. -/
noncomputable def tot (L : List V) (f : V → Nat) : Nat :=
  (L.map f).sum

/-- Cardinality relative to the given enumeration. -/
noncomputable def sz (L : List V) (P : V → Prop) : Nat :=
  tot L (fun x => gate (P x) 1)

def independent (A : V → V → Prop) (S : V → Prop) : Prop :=
  ∀ x y, S x → S y → ¬ A x y

/-- Reachability in a graph, including paths of length zero. -/
inductive Reach {V : Type} (A : V → V → Prop) (x : V) : V → Prop where
  | refl : Reach A x x
  | step {y z : V} : Reach A x y → A y z → Reach A x z

def connected {V : Type} (A : V → V → Prop) : Prop :=
  ∀ x y, Reach A x y

end MaxInd

namespace MaxInd.WOW281
variable {V : Type}

/-- Every vertex needs a neighbor in S, including the vertices of S. -/
def totalDominating (A : V → V → Prop) (S : V → Prop) : Prop :=
  ∀ x, ∃ y, S y ∧ A x y

def hasTotalDomination (L : List V) (A : V → V → Prop) (k : Nat) : Prop :=
  (∃ S, totalDominating A S ∧ sz L S = k) ∧
  (∀ S, totalDominating A S → k ≤ sz L S)

/-- A matching lists one orientation of each of its edges. -/
def endpoints (E : List (V × V)) : List V :=
  E.flatMap (fun e => [e.1, e.2])

def matching (A : V → V → Prop) (E : List (V × V)) : Prop :=
  (∀ e ∈ E, A e.1 e.2) ∧ (endpoints E).Nodup

def hasMatchingNumber (A : V → V → Prop) (k : Nat) : Prop :=
  (∃ E, matching A E ∧ E.length = k) ∧
  (∀ E, matching A E → E.length ≤ k)

/-- The loopless complement. -/
def complAdj (A : V → V → Prop) (v x : V) : Prop :=
  v ≠ x ∧ ¬ A v x

/-- S is independent in the complement induced on the open
complement-neighborhood of v. The ambient list still counts S. -/
def localIndependent (A : V → V → Prop) (v : V) (S : V → Prop) : Prop :=
  (∀ x, S x → complAdj A v x) ∧ independent (complAdj A) S

def hasLocalAlpha (L : List V) (A : V → V → Prop) (v : V) (k : Nat) : Prop :=
  (∃ S, localIndependent A v S ∧ sz L S = k) ∧
  (∀ S, localIndependent A v S → sz L S ≤ k)

/-- Both the minimum local independence number and its frequency.
The function records attained maxima at every vertex. -/
def hasMinFrequency (L : List V) (A : V → V → Prop) (ell f : Nat) : Prop :=
  ∃ val : V → Nat, (∀ v, hasLocalAlpha L A v (val v)) ∧
    (∃ v, val v = ell) ∧ (∀ v, ell ≤ val v) ∧
    sz L (fun v => val v = ell) = f

def graph (L : List V) (A : V → V → Prop) : Prop :=
  L.Nodup ∧ (∀ v, v ∈ L) ∧ (∀ x y, A x y → A y x) ∧
    (∀ x, ¬ A x x) ∧ connected A

def parameters (L : List V) (A : V → V → Prop) (g m e f : Nat) : Prop :=
  hasTotalDomination L A g ∧ hasMatchingNumber A m ∧ hasMinFrequency L A e f

def errorAt (n : Nat) (d : Int) : Prop :=
  ∃ (W : Type) (L : List W) (A : W → W → Prop) (g m e f : Nat),
    L.length = n ∧ graph L A ∧ parameters L A g m e f ∧
      (g : Int) - (m : Int) - (f : Int) = d

def target (n : Nat) : Int := max 0 (((n : Int) - 10) / 3)

theorem wellDefined (L : List V) (A : V → V → Prop) (G : graph L A)
    (hn : 3 ≤ L.length) :
    ∃ g m e f, parameters L A g m e f ∧
      ∀ g' m' e' f', parameters L A g' m' e' f' →
        g = g' ∧ m = m' ∧ e = e' ∧ f = f' := by sorry

theorem maximumError (n : Nat) (hn : 3 ≤ n) :
    errorAt n (target n) ∧ ∀ d : Int, errorAt n d → d ≤ target n := by sorry

theorem violationOrders (n : Nat) (hn : 3 ≤ n) :
    (∃ d : Int, errorAt n d ∧ 0 < d) ↔ 13 ≤ n := by sorry

end MaxInd.WOW281
