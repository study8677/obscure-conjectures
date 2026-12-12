import AWGNFourteenthOneGuardTwoRetainedPairOther
import AWGNFourLabelOpposedExterior

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 12500000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_two_retained_secondary_canonical_short {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k) (d l : Fin B.b) (dl : d≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : B.k i+1=2) (hj : B.k j=1) (hk : B.k k=1) (K0 : 0≤K)
    (iz : (P.cov i).pk.weight=0) (r : R) (rp : 0<r)
    (opp : (P.cov i).pk.val=(fun a=> -(r*v (B.D d) a)))
    (L : LowOneGuardInitialActivationSevenResidual B i j d P y)
    (kd : ∀ u l,B.A k u≠B.activatesOneSites i d l) :
    let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
    let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
    let E := B.activatesOneProbes i d
    let Q := joinVectors E (joinVectors T U)
    CoordinateIndependent Q →
    (∀ a b,dot (P.W0 a) (Q b)=0) → (∀ u a,dot (Q u) (y a)=0) →
    (∀ u,dot (Q u) (P.cov j).pk.val=0) → (∀ u,dot (Q u) (P.cov k).pk.val=0) →
    (∀ u,dot (Q u) (v (B.D l))=0) →
    (Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    (Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1))) ∨
    ∃ σ : Nat→Nat,∃ _ss : StrictSteps σ,∃ X : HistoricalCompactOn L.stage P.W0 ω v σ,
      let C : Fin 4→Fin (n+7)→R := Fin.addCases (m:=3) (n:=1)
        (Fin.cases X.val (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val))) (fun _=>v (B.D l))
      let g : Fin 4→R := Fin.addCases (m:=3) (n:=1)
        (Fin.cases X.weight (Fin.cases (P.cov j).pk.weight (fun _ : Fin 1=>(P.cov k).pk.weight))) (fun _=>0)
      FourLabelOpposedExterior C g y 0 1 ∨ FourLabelOpposedExterior C g y 0 2 ∨
      FourLabelOpposedExterior C g y 0 3 ∨ FourLabelOpposedExterior C g y 1 3 ∨ FourLabelOpposedExterior C g y 2 3 := by
  intro T U E Q qi qw qy qj qk qg
  rcases B.one_guard_two_retained_secondary_pair_other i j k ij ik jk d l dl P sp y yl rank hj hk K0 iz r rp opp L kd qi qw qy qj qk qg with
    done|⟨σ,ss,X,a,I,c,af,ii,iw,cp,cz,ci,out,notPure⟩
  · exact Or.inl done
  subst a
  let C0 : Fin 3→Fin (n+7)→R := Fin.cases X.val (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val))
  let g0 : Fin 3→R := Fin.cases X.weight (Fin.cases (P.cov j).pk.weight (fun _ : Fin 1=>(P.cov k).pk.weight))
  let C : Fin 4→Fin (n+7)→R := Fin.addCases (m:=3) (n:=1) C0 (fun _=>v (B.D l))
  let g : Fin 4→R := Fin.addCases (m:=3) (n:=1) g0 (fun _=>0)
  let V : Fin (3+(1+f))→Fin (n+7)→R := Fin.addCases C0 (Fin.addCases (fun _ : Fin 1=>v (B.D l)) y)
  let w : Fin (3+(1+f))→R := Fin.addCases g0 (Fin.addCases (fun _ : Fin 1=>(0:R)) (fun _ : Fin f=>1))
  have ev b : V (fourLabelWithFiniteIndex f b)=C b := by
    refine Fin.addCases (m:=3) (n:=1) (motive:=fun b=>V (fourLabelWithFiniteIndex f b)=C b) ?_ ?_ b
    · intro a
      rw [show fourLabelWithFiniteIndex f (Fin.castAdd 1 a)=Fin.castAdd (1+f) a from Fin.ext rfl]
      simp only [C,V,Fin.addCases_left]
    · intro a
      rw [show fourLabelWithFiniteIndex f (Fin.natAdd 3 a)=Fin.natAdd 3 (Fin.castAdd f a) from Fin.ext rfl]
      simp only [C,V,Fin.addCases_right,Fin.addCases_left]
  have ew b : w (fourLabelWithFiniteIndex f b)=g b := by
    refine Fin.addCases (m:=3) (n:=1) (motive:=fun b=>w (fourLabelWithFiniteIndex f b)=g b) ?_ ?_ b
    · intro a
      rw [show fourLabelWithFiniteIndex f (Fin.castAdd 1 a)=Fin.castAdd (1+f) a from Fin.ext rfl]
      simp only [g,w,Fin.addCases_left]
    · intro a
      rw [show fourLabelWithFiniteIndex f (Fin.natAdd 3 a)=Fin.natAdd 3 (Fin.castAdd f a) from Fin.ext rfl]
      simp only [g,w,Fin.addCases_right,Fin.addCases_left]
  obtain ⟨b,q,lt,bal,slots⟩ := four_label_short_circuit_oriented C g y V w ev ew
    (fun a=>by simp only [V,Fin.addCases_right]) (fun a=>by simp only [w,Fin.addCases_right])
    I c ii iw cp cz ci out
  apply Or.inr
  refine ⟨σ,ss,X,?_⟩
  have cases (b : Fin 4) : b=0 ∨ b=1 ∨ b=2 ∨ b=3 :=
    (by decide : ∀ b : Fin 4,b=0 ∨ b=1 ∨ b=2 ∨ b=3) b
  rcases cases b with rfl|rfl|rfl|rfl <;> rcases cases q with rfl|rfl|rfl|rfl
  all_goals try exact False.elim ((by decide : ¬ _ < _) lt)
  · exact Or.inl bal
  · exact Or.inr (Or.inl bal)
  · exact Or.inr (Or.inr (Or.inl bal))
  · exfalso
    apply notPure
    intro a
    rcases slots a with h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl bal)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr bal)))

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
