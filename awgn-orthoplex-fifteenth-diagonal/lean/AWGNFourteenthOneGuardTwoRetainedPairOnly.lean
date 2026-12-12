import AWGNFourteenthOneGuardTwoRetainedAtMostThree
import AWGNFourteenthOneGuardSecondaryPureTriangleCircuit
import AWGNFourteenthOneGuardHistoryCoverGuardCircuit
import AWGNFourteenthOneGuardHistoryOtherCoverGuardCircuit
import AWGNFourteenthOneGuardTwoCoversGuardCircuit
import AWGNHistoryTwoRetainedGuardThreeSpace
import AWGNFourteenthOneGuardTwoRetainedFirstDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 12500000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_two_retained_secondary_pair_only {m n f h : Nat}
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
    (Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1))) ∨
    ∃ σ : Nat→Nat,∃ _ss : StrictSteps σ,∃ X : HistoricalCompactOn L.stage P.W0 ω v σ,
      let V : Fin (3+(1+f))→Fin (n+7)→R := Fin.addCases
        (Fin.cases X.val (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val))) (Fin.addCases (fun _ : Fin 1=>v (B.D l)) y)
      let g : Fin (3+(1+f))→R := Fin.addCases
        (Fin.cases X.weight (Fin.cases (P.cov j).pk.weight (fun _ : Fin 1=>(P.cov k).pk.weight)))
        (Fin.addCases (fun _ : Fin 1=>(0:R)) (fun _ : Fin f=>1))
      ∃ (a : Nat) (I : Fin (a+1)→Fin (3+(1+f))) (c : Fin (a+1)→R),
        a=1 ∧ Function.Injective I ∧ (∀ i,g (I i)=0) ∧ (∀ i,0<c i) ∧
        coordinates (fun i=>V (I i)) c=(fun _=>0) ∧
        (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
        (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) := by
  intro T U E Q qi qw qy qj qk qg
  rcases B.one_guard_two_retained_secondary_at_most_three i j k jk d l dl P sp y yl rank hj hk K0 L kd qi qw qy qj qk qg with
    (direct|closed)|⟨σ,ss,X,a,I,c,al,ah,ii,iw,cp,cz,ci,out⟩
  · exact Or.inl (Or.inl direct)
  · exact Or.inl (Or.inr (Or.inr closed))
  by_cases tri : a=2
  · subst a
    let g : Fin (3+(1+f))→R := Fin.addCases
      (Fin.cases X.weight (Fin.cases (P.cov j).pk.weight (fun _ : Fin 1=>(P.cov k).pk.weight)))
      (Fin.addCases (fun _ : Fin 1=>(0:R)) (fun _ : Fin f=>1))
    have small (a : Fin (3+(1+f))) : g a=0→a.val<4 := by
      refine Fin.addCases (motive:=fun a=>g a=0→a.val<4) ?_ ?_ a
      · intro t _
        have h:=t.isLt
        change t.val<4
        omega
      · intro t
        refine Fin.addCases (motive:=fun t=>g (Fin.natAdd 3 t)=0→(Fin.natAdd 3 t).val<4) ?_ ?_ t
        · intro d _
          have h:=d.isLt
          change 3+d.val<4
          omega
        · intro u h
          simp only [g,Fin.addCases_right] at h
          grind only
    let J (a : Fin 3) : Fin 4 := ⟨(I a).val,small _ (iw a)⟩
    have missing : ∃ k : Fin 4,∀ a,J a≠k := by
      have test : ∀ u v w : Fin 4,∃ a : Fin 4,u≠a ∧ v≠a ∧ w≠a := by decide
      obtain ⟨k,v₀,v₁,v₂⟩ := test (J 0) (J 1) (J 2)
      refine ⟨k,fun a=>?_⟩
      have h : a=0 ∨ a=1 ∨ a=2 := (by decide : ∀ a : Fin 3,a=0 ∨ a=1 ∨ a=2) a
      rcases h with rfl|rfl|rfl
      · exact v₀
      · exact v₁
      · exact v₂
    obtain ⟨b,miss⟩ := missing
    have hit : ∀ a,∃ k,omitFamilyIndex b k=J a :=
      fun a=>(by decide : ∀ u v : Fin 4,u≠v→∃ k,omitFamilyIndex v k=u) (J a) b (miss a)
    have cases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 := (by decide : ∀ b : Fin 4,b=0 ∨ b=1 ∨ b=2 ∨ b=3) b
    let K0' : Fin 3→Fin (3+(1+f)) := Fin.cases (Fin.castAdd (1+f) (1:Fin 3))
      (Fin.cases (Fin.castAdd (1+f) (2:Fin 3)) (fun _ : Fin 1=>Fin.natAdd 3 (Fin.castAdd f (0:Fin 1))))
    let K1 : Fin 3→Fin (3+(1+f)) := Fin.cases (Fin.castAdd (1+f) (0:Fin 3))
      (Fin.cases (Fin.castAdd (1+f) (2:Fin 3)) (fun _ : Fin 1=>Fin.natAdd 3 (Fin.castAdd f (0:Fin 1))))
    let K2 : Fin 3→Fin (3+(1+f)) := Fin.cases (Fin.castAdd (1+f) (0:Fin 3))
      (Fin.cases (Fin.castAdd (1+f) (1:Fin 3)) (fun _ : Fin 1=>Fin.natAdd 3 (Fin.castAdd f (0:Fin 1))))
    have val0 a : (K0' a).val=(omitFamilyIndex (0:Fin 4) a).val := by
      have h : a=0 ∨ a=1 ∨ a=2 := (by decide : ∀ a : Fin 3,a=0 ∨ a=1 ∨ a=2) a
      rcases h with rfl|rfl|rfl <;> rfl
    have val1 a : (K1 a).val=(omitFamilyIndex (1:Fin 4) a).val := by
      have h : a=0 ∨ a=1 ∨ a=2 := (by decide : ∀ a : Fin 3,a=0 ∨ a=1 ∨ a=2) a
      rcases h with rfl|rfl|rfl <;> rfl
    have val2 a : (K2 a).val=(omitFamilyIndex (2:Fin 4) a).val := by
      have h : a=0 ∨ a=1 ∨ a=2 := (by decide : ∀ a : Fin 3,a=0 ∨ a=1 ∨ a=2) a
      rcases h with rfl|rfl|rfl <;> rfl
    have val3 a : a.val=(omitFamilyIndex (3:Fin 4) a).val := by
      have h : a=0 ∨ a=1 ∨ a=2 := (by decide : ∀ a : Fin 3,a=0 ∨ a=1 ∨ a=2) a
      rcases h with rfl|rfl|rfl <;> rfl
    rcases cases with rfl|rfl|rfl|rfl
    · have inc a : ∃ k,K0' k=I a := by
        obtain ⟨k,e⟩ := hit a
        exact ⟨k,Fin.ext ((val0 k).trans (congrArg (fun a : Fin 4=>a.val) e))⟩
      exact Or.inl (Or.inr (B.one_guard_secondary_two_covers_guard_circuit i j k ij ik jk d l dl P K0 sp y yl rank hj hk
        L kd σ ss X iz r rp opp I c ii iw cp cz ci out inc qi qw qy qj qk qg))
    · have inc a : ∃ k,K1 k=I a := by
        obtain ⟨k,e⟩ := hit a
        exact ⟨k,Fin.ext ((val1 k).trans (congrArg (fun a : Fin 4=>a.val) e))⟩
      exact Or.inl (Or.inr (B.one_guard_secondary_history_other_cover_guard_circuit i j k ij ik jk d l dl P K0 sp y yl rank hj hk
        j L L.jdis kd σ ss X I c ii iw cp cz ci out inc qi qw qy qj qk qg))
    · have inc a : ∃ k,K2 k=I a := by
        obtain ⟨k,e⟩ := hit a
        exact ⟨k,Fin.ext ((val2 k).trans (congrArg (fun a : Fin 4=>a.val) e))⟩
      exact Or.inl (Or.inr (B.one_guard_secondary_history_cover_guard_circuit i j k ij ik jk d l dl P K0 sp y yl rank hj hk
        j L L.jdis kd σ ss X I c ii iw cp cz ci out inc qi qw qy qj qk qg))
    · have inc a : ∃ k : Fin 3,Fin.castAdd (1+f) k=I a := by
        obtain ⟨k,e⟩ := hit a
        exact ⟨k,Fin.ext ((val3 k).trans (congrArg (fun a : Fin 4=>a.val) e))⟩
      exact Or.inl (Or.inr (Or.inr (B.one_guard_secondary_pure_triangle_circuit i j k jk d l dl P K0 sp y yl rank hj hk
        L kd σ ss X I c ii iw cp cz ci out inc qi qw qy qj qk qg)))
  · exact Or.inr ⟨σ,ss,X,a,I,c,by omega,ii,iw,cp,cz,ci,out⟩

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
