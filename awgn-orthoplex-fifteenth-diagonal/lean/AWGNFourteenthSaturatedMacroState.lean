import AWGNFourteenthExactGuardFamilyAdvance
import AWGNFourteenthAlignNewCoverSelectedGuardsOnHistoryClock
import AWGNPreparedFamilySaturatedGuardStep

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

def saturatedAppendSites {m a r : Nat}
    (A : Fin (a+1)→CentroidBlock m) (D : Fin r→CentroidBlock m) :
    Fin ((a+r)+1)→CentroidBlock m :=
  fun z=>Fin.addCases A D (Fin.cast (by omega : (a+r)+1=(a+1)+r) z)

section
variable {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
  {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
  {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
  (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)

def SaturatedMacroForeign (τ : Nat→Nat) {a e : Nat}
    (A : Fin (a+1)→CentroidBlock m) (E : Fin e→Fin (n+7)→R) : Prop :=
  ∀ {b u : Nat} {C : Fin b→CentroidBlock m} {Q : Fin u→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame C Q)
    (δ : Nat→Nat) (Y : HistoricalCompactOn L P.W0 ω v δ)
    (χ : Nat→Nat),StrictSteps χ→(∀ t,τ (χ t)=L.σ (δ t))→
    (∀ a b,A a≠C b)→∀ a,dot (E a) Y.val=0

def SaturatedMacroRetune (τ : Nat→Nat) {a e : Nat}
    (A : Fin (a+1)→CentroidBlock m) (E : Fin e→Fin (n+7)→R)
    (w : R) (x : Fin (n+7)→R) : Prop :=
  ∀ (χ : Nat→Nat),StrictSteps χ→∀ {r : Nat} (D : Fin r→Fin B.b),Function.Injective D →
    (∀ d a,B.D (D d)≠A a)→(∀ a d,dot (E a) (v (B.D (D d)))=0) →
    ∀ (c : Fin r→R),(∀ d,0<c d)→w=0→
    x=(fun j=> -(coordinates (fun d=>v (B.D (D d))) c j)) →
    ∃ (ρ : Nat→Nat),StrictSteps ρ ∧
      ∃ L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (saturatedAppendSites A (fun d=>B.D (D d))) (joinVectors E (fun d=>v (B.D (D d)))),
        ∀ t,L.σ t=τ (χ (ρ t))

structure SaturatedMacroAt (τ : Nat→Nat) where
  a : Nat
  e : Nat
  A : Fin (a+1)→CentroidBlock m
  E : Fin e→Fin (n+7)→R
  ag : ∀ j,A j∈base
  ai : Function.Injective A
  ei : CoordinateIndependent E
  ew : ∀ i j,dot (P.W0 i) (E j)=0
  α : Nat→Fin (a+1)→R
  ap : ∀ t j,0≤α t j
  am : ∀ t,finSum (α t)=1
  prep : PreparedBlockCrossBudget (fun t=>P.W (τ t)) (fun t=>Z (τ t)) P.o (fun D=>D∈base)
    (fun t=>s (τ t)) K P.S A α
  w : R
  x : Fin (n+7)→R
  mass : w+coordSize x=1
  xw : ∀ i,dot (P.W0 i) x=0
  xe : ∀ i,dot (E i) x=0
  lw : let U t := coordinates (fun j=>Z (τ t) (A j)) (α t)
       let R0 t := orthogonalResidual (fun i=>P.W (τ t) (prep.p i)) (prep.hp t) (U t)
       RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>R0 t) 0) w
  lv : let U t := coordinates (fun j=>Z (τ t) (A j)) (α t)
       let R0 t := orthogonalResidual (fun i=>P.W (τ t) (prep.p i)) (prep.hp t) (U t)
       ∀ i,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>R0 t) 0*R0 t i) (x i)
  cross : SaturatedMacroForeign B P τ A E
  advance : SaturatedMacroRetune B P τ A E w x

def SaturatedMacroAt.along {τ : Nat→Nat} (M : SaturatedMacroAt B P τ)
    (χ : Nat→Nat) (hs : StrictSteps χ) : SaturatedMacroAt B P (fun t=>τ (χ t)) where
  a := M.a
  e := M.e
  A := M.A
  E := M.E
  ag := M.ag
  ai := M.ai
  ei := M.ei
  ew := M.ew
  α := fun t=>M.α (χ t)
  ap := fun t=>M.ap (χ t)
  am := fun t=>M.am (χ t)
  prep := M.prep.along χ hs
  w := M.w
  x := M.x
  mass := M.mass
  xw := M.xw
  xe := M.xe
  lw := limit_along_strict_steps _ _ M.lw χ hs
  lv := fun i=>limit_along_strict_steps _ _ (M.lv i) χ hs
  cross := by
    intro b u C Q L δ Y ξ es eq dis
    exact M.cross L δ Y (fun t=>χ (ξ t)) (strict_steps_compose_sequences χ ξ hs es) eq dis
  advance := by
    intro ξ es r D Di da eg c cp wz anti
    exact M.advance (fun t=>χ (ξ t)) (strict_steps_compose_sequences χ ξ hs es) D Di da eg c cp wz anti

theorem SaturatedMacroAt.nonzero_of_weight_zero {τ : Nat→Nat} (M : SaturatedMacroAt B P τ) (wz : M.w=0) :
    ∃ j,M.x j≠0 := by
  classical
  apply Classical.byContradiction
  intro no
  have eq : M.x=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun h=>no ⟨a,h⟩))
  have mass := M.mass
  rw [eq,wz] at mass
  simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mass
  grind only

def SaturatedMacroAt.ofHistory {a e : Nat} {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (ag : ∀ j,A j∈base) (ai : Function.Injective A) (ei : CoordinateIndependent E)
    (ew : ∀ i j,dot (P.W0 i) (E j)=0) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (cross : SaturatedMacroForeign B P (fun t=>L.σ (σ t)) A E) :
    SaturatedMacroAt B P (fun t=>L.σ (σ t)) where
  a := a
  e := e
  A := A
  E := E
  ag := ag
  ai := ai
  ei := ei
  ew := ew
  α := fun t=>L.θ (σ t)
  ap := fun t i=>le_of_lt (L.tp (σ t) i)
  am := fun t=>L.tm (σ t)
  prep := X.block
  w := X.weight
  x := X.val
  mass := X.mass
  xw := X.orthW
  xe := X.orthE
  lw := X.limW
  lv := X.limV
  cross := cross
  advance := by
    intro χ hs r D Di da eg c cp wz opp
    obtain ⟨J,stage,eq,_,_,_,_,_,_⟩ := B.exact_guard_family_history_advance D Di P K0 sp L ag ai da ei ew eg
      (fun t=>σ (χ t)) (strict_steps_compose_sequences σ χ ss hs) (X.along χ hs) wz c cp opp
    exact ⟨fun t=>t+J,(fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J),stage,eq⟩

end

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
