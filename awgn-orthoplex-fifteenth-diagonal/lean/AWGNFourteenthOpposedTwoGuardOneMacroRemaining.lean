import AWGNFourteenthOpposedTwoGuardBothMacrosCircuit
import AWGNOpposedTwoGuardFiniteSupports
import AWGNAppendGuardSizedWitness
import AWGNFourteenthOpposedNormalPlaneFrame
import AWGNCompactNormalDimensionNoGuards
import AWGNPreparedFamilyRelativeScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 23000000 in
theorem RankThreeOpposedTwoGuardPacketSeven.opposed_two_guard_one_macro_remaining {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacketSeven H (fun _=>k)) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ a,dot (P.cov j).pk.val (v (B.D a))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let ρ := fun t=>R0.σ t+H.J
    let p := (P.cov k).pk
    let F : Fin (B.b+f)→CentroidBlock m := Fin.addCases B.D B.F
    let U := fun t=>coordinates (fun a=>Z (ρ t) (B.opposedSites i j a)) (H.α (R0.σ t))
    let C := fun t=>coordinates (fun a=>Z (ρ t) (B.A k a)) (p.α (ρ t))
    let Q := fun t=>orthogonalResidual (fun a=>P.W (ρ t) (R0.head.p a)) (R0.head.hp t) (U t)
    let T := fun t=>orthogonalResidual (fun a=>P.W (ρ t) (p.p a)) (p.h (ρ t)) (C t)
    let Raw : Nat→Fin (2+(B.b+f))→Fin (n+7)→R :=
      fun t=>Fin.addCases (Fin.cases (U t) (fun _ : Fin 1=>C t)) (fun a=>Z (ρ t) (F a))
    let Pr : Nat→Fin (2+(B.b+f))→Fin (n+7)→R :=
      fun t=>Fin.addCases (Fin.cases (Q t) (fun _ : Fin 1=>T t)) (fun a=>Z (ρ t) (F a))
    let g : Fin (2+(B.b+f))→R := Fin.addCases (Fin.cases R0.Ω (fun _ : Fin 1=>p.weight))
      (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    let V : Fin (2+(B.b+f))→Fin (n+7)→R := Fin.addCases (Fin.cases R0.x (fun _ : Fin 1=>p.val))
      (Fin.addCases (fun d=>v (B.D d)) y)
    (Nonempty (DependentSizedSubtargetWitness (2+B.b) (fun D=>D∈base) Z B.F (f+1)) ∨
      OneMacroTerminalSevenResidual base Z B.F (f+1)) ∨
    ((∀ a b,a≠b→RelativeScoreTail (fun t=>dot (Raw t a) (Raw t b)) (fun t=>dot (Pr t a) (Pr t b)) K) ∧
     ∃ (a : Nat) (I : Fin (a+1)→Fin (2+(B.b+f))) (c : Fin (a+1)→R),
      1≤a ∧ a≤2 ∧ Function.Injective I ∧ (∀ i,g (I i)=0) ∧
      (∀ i,0<c i) ∧ coordinates (fun i=>V (I i)) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) ∧
      (∃ t,(I t).val<2) ∧ ¬((∃ t,(I t).val=0) ∧ (∃ t,(I t).val=1))) := by
  classical
  intro ρ p F U C Q T Raw Pr g V
  rcases R0.opposed_two_guard_at_most_three ki kj rank hb qd K0 sp yl with done|⟨rel,a,I,c,al,ah,Ii,Iz,cp,cz,ci,out,one⟩
  · exact Or.inl done
  by_cases both : (∃ t,(I t).val=0) ∧ (∃ t,(I t).val=1)
  · obtain ⟨b0,b1⟩ := both
    have small (t : Fin (2+(B.b+f))) : g t=0→t.val<4 := by
      refine Fin.addCases (motive:=fun t=>g t=0→t.val<4) ?_ ?_ t
      · intro t _
        have h:=t.isLt
        change t.val<4
        omega
      · intro t
        refine Fin.addCases (motive:=fun t=>g (Fin.natAdd 2 t)=0→(Fin.natAdd 2 t).val<4) ?_ ?_ t
        · intro d _
          have h:=d.isLt
          change 2+d.val<4
          omega
        · intro u h
          simp only [g,Fin.addCases_right] at h
          grind only
    let J (t : Fin (a+1)) : Fin 4 := ⟨(I t).val,small _ (Iz t)⟩
    have JI : Function.Injective J := fun u v e=>Ii (Fin.ext (congrArg (fun j : Fin 4=>j.val) e))
    have J0 : ∃ t,J t=0 := by obtain ⟨t,e⟩ := b0; exact ⟨t,Fin.ext e⟩
    have J1 : ∃ t,J t=1 := by obtain ⟨t,e⟩ := b1; exact ⟨t,Fin.ext e⟩
    apply Or.inl
    apply Or.inr
    by_cases aa : a=1
    · subst a
      let Active : Fin 0→Fin B.b := Fin.elim0
      let Spare : Fin 2→Fin B.b := Fin.cast hb.symm
      have Si : Function.Injective Spare := fun _ _ e=>Fin.ext (congrArg (fun a : Fin B.b=>a.val) e)
      apply R0.opposed_two_guard_both_macros_circuit ki kj rank (by decide : 0+2=2) qd K0 sp yl Active
        (fun a=>Fin.elim0 a) Spare Si (fun a=>Fin.elim0 a) I c Ii Iz cp cz ci out
      intro t
      rcases two_guard_both_macros_pair_labels J J0 J1 t with h|h
      · exact ⟨0,Fin.ext (congrArg (fun u : Fin 4=>u.val) h).symm⟩
      · exact ⟨1,Fin.ext (congrArg (fun u : Fin 4=>u.val) h).symm⟩
    · have a2 : a=2 := by omega
      subst a
      obtain ⟨d,shape⟩ := two_guard_both_macros_triangle_labels J (fun _ _ e=>JI e) J0 J1
      let spare : Fin 2 := if d=0 then 1 else 0
      have dS : d≠spare := by
        have ds : d=0 ∨ d=1 := (by decide : ∀ i : Fin 2,i=0 ∨ i=1) d
        rcases ds with rfl|rfl <;> decide
      let Active : Fin 1→Fin B.b := fun _=>Fin.cast hb.symm d
      let Spare : Fin 1→Fin B.b := fun _=>Fin.cast hb.symm spare
      have sep a b : Active a≠Spare b := fun e=>dS (Fin.ext (congrArg (fun a : Fin B.b=>a.val) e))
      apply R0.opposed_two_guard_both_macros_circuit ki kj rank (by decide : 1+1=2) qd K0 sp yl Active
        (fun _ _ _=>Subsingleton.elim _ _) Spare (fun _ _ _=>Subsingleton.elim _ _) sep I c Ii Iz cp cz ci out
      intro t
      rcases shape t with h|h|h
      · exact ⟨0,Fin.ext (congrArg (fun u : Fin 4=>u.val) h).symm⟩
      · exact ⟨1,Fin.ext (congrArg (fun u : Fin 4=>u.val) h).symm⟩
      · refine ⟨2,Fin.ext ?_⟩
        have e := congrArg (fun u : Fin 4=>u.val) h
        change (I t).val=(d.val+1)+1 at e
        change 2+d.val=(I t).val
        omega
  · exact Or.inr ⟨rel,a,I,c,al,ah,Ii,Iz,cp,cz,ci,out,one,both⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
