import AWGNPolarComplementGuardTransfer
import AWGNStaticPolarTargetCast
import AWGNOneDivergentMacroGuardCensus
import AWGNPreparedBoundedCrossTarget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 20000000 in
theorem one_macro_after_blend_terminal_or_supportSevenResidual {m n e d b a f : Nat} (size : e+d+b=7)
    (W : Nat→Fin n→Fin (n+7)→R) (Head : Fin (n+e)→Fin (n+7)→R)
    (HI : CoordinateIndependent Head)
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K S : R) (A : Fin a→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (fg : ∀ i,good (F i)) (fa : ∀ i j,F i≠A j)
    (γ : Nat→Fin a→R)
    (B : PreparedBlockCrossBudget W Z o good s K S A γ)
    (V : Fin b→Fin (n+7)→R) (VI : CoordinateIndependent V)
    (off : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (x : Fin (n+7)→R) (Ω : R) (y : Fin f→Fin (n+7)→R)
    (xM : Ω+coordSize x=1)
    (xN : ∀ i,dot (Head i) x=0) (yN : ∀ i j,dot (Head i) (y j)=0) (VN : ∀ i j,dot (Head i) (V j)=0)
    (xPol : ∀ i,dot (V i) x≤0) (yPol : ∀ i j,dot (V i) (y j)≤0)
    (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (γ t)
    let P := fun t=>orthogonalResidual (fun i=>W t (B.p i)) (B.hp t) (U t)
    let q := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
    RealConverges q Ω →
    (∀ j,RealConverges (fun t=>q t*P t j) (x j)) →
    (HasTargetDotEdges ((1+f)-d) (fun t=>Fin.cases (U t) (fun i=>Z t (F i)))) ∨
    (HasTargetDotEdges ((1+f)-d) (fun t i=>Z t (F i))) ∨
    (Ω=0 ∧ ∃ c : Fin b→R,(∀ i,0≤c i) ∧ x=(fun j=> -(coordinates V c j)) ∧
      (∃ i,0<c i) ∧ (∀ i j,c i=0→0<c j→dot (V i) (V j)=0) ∧
      (∀ i,0<c i→∀ j,dot (V i) (y j)=0)) := by
  intro U P q qL xL
  have qp t : 0<q t := compact_weight_positive _ _
  have Ω0 : 0≤Ω := limit_preserves_le (fun _=>0) q _ _ (limit_const 0) qL ⟨0,fun t _=>le_of_lt (qp t)⟩
  have yz i j : RealConverges (fun t=>dot (Z t (F i)) (Z t (F j))) (dot (y i) (y j)) :=
    limit_dot _ _ _ _ (yl i) (yl j)
  have dim : (n+e)+(d+b)=n+7 := by omega
  by_cases Ωp : 0<Ω
  · left
    let z := fun j=>x j/Ω
    have zL j : RealConverges (fun t=>P t j) (z j) :=
      recovery_limit_when_weight_positive _ _ _ _ Ωp qL (xL j)
    have zz : z=(fun j=>(1/Ω)*x j) := by funext j;dsimp [z];grind only
    have zN i : dot (Head i) z=0 := by rw [zz,dot_scale_right_real,xN,AwgnFieldToolkit.mul_zero]
    have zp i : dot (V i) z≤0 := by
      rw [zz,dot_scale_right_real]
      have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (xPol i) (le_of_lt (inverse_positive_of_positive _ Ωp))
      rwa [AwgnFieldToolkit.mul_zero] at H
    let M : Nat→Fin (f+1)→Fin (n+7)→R := fun t=>Fin.cases (U t) (fun i=>Z t (F i))
    let L : Fin (f+1)→Fin (n+7)→R := Fin.cases z y
    have LN i j : dot (Head i) (L j)=0 := Fin.cases (motive:=fun j=>dot (Head i) (L j)=0) (zN i) (yN i) j
    have LP i j : dot (V i) (L j)≤0 := Fin.cases (motive:=fun j=>dot (V i) (L j)≤0) (zp i) (yPol i) j
    have xz i : RealConverges (fun t=>dot (U t) (Z t (F i))) (dot z (y i)) :=
      relative_score_tail_limit (B.external_relative _ (fg i) (fa i)) (limit_dot _ _ _ _ zL (yl i))
    have lim i j : i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (dot (L i) (L j)) := by
      refine Fin.cases (motive:=fun i=>i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (dot (L i) (L j))) ?_ ?_ i
      · exact Fin.cases (motive:=fun j=>(0:Fin (f+1))≠j→RealConverges (fun t=>dot (M t 0) (M t j)) (dot (L 0) (L j)))
          (fun h=>False.elim (h rfl)) (fun k _=>xz k) j
      · intro i
        refine Fin.cases (motive:=fun j=>i.succ≠j→RealConverges (fun t=>dot (M t i.succ) (M t j)) (dot (L i.succ) (L j))) ?_ ?_ j
        · intro _
          change RealConverges (fun t=>dot (Z t (F i)) (U t)) (dot (y i) z)
          simpa only [dot_comm (Z _ (F i)) (U _),dot_comm (y i) z] using xz i
        · exact fun j _=>yz i j
    have H := finite_score_target_after_independent_polar_drop dim Head HI M L V LN VN VI off LP lim
    simpa only [show f+1=1+f by omega] using H
  · have Ωz : Ω=0 := by grind only
    have xnz : ∃ j,x j≠0 := by
      apply Classical.byContradiction
      intro H
      have E : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>H ⟨j,h⟩))
      rw [E,Ωz] at xM
      have C : coordSize (fun _ : Fin (n+7)=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
      rw [C] at xM;grind only
    have yB i : dot x (y i)≤0 :=
      normalized_relative_pair_score_nonpositive _ P (fun t=>Z t (F i)) q (fun _=>1) K 0 1 x (y i)
        (B.external_relative _ (fg i) (fa i)) (fun t=>le_of_lt (qp t)) (fun _=>by grind only)
        (Ωz ▸ qL) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul]) xL
        (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using yl i j)
    rcases one_divergent_macro_independent_or_negative_guard_span V VI off x xnz xPol with BI|⟨c,c0,xe,cp,sep⟩
    · right;left
      let D := joinVectors (fun _ : Fin 1=>x) V
      have DN i j : dot (Head i) (D j)=0 := Fin.addCases (motive:=fun j=>dot (Head i) (D j)=0)
        (fun _=>by simpa only [D,joinVectors,Fin.addCases_left] using xN i)
        (fun j=>by simpa only [D,joinVectors,Fin.addCases_right] using VN i j) j
      have DP i j : dot (D i) (y j)≤0 := Fin.addCases (motive:=fun i=>dot (D i) (y j)≤0)
        (fun _=>by simpa only [D,joinVectors,Fin.addCases_left] using yB j)
        (fun i=>by simpa only [D,joinVectors,Fin.addCases_right] using yPol i j) i
      have nn i j : i≠j→dot (D i) (D j)≤0 := by
        refine Fin.addCases (motive:=fun i=>i≠j→dot (D i) (D j)≤0) ?_ ?_ i
        · intro i
          refine Fin.addCases (motive:=fun j=>Fin.castAdd b i≠j→dot (D (Fin.castAdd b i)) (D j)≤0) ?_ ?_ j
          · intro k h;exact False.elim (h (congrArg (Fin.castAdd b) (Subsingleton.elim _ _)))
          · intro k _
            simpa only [D,joinVectors,Fin.addCases_left,Fin.addCases_right,dot_comm x] using xPol k
        · intro i
          refine Fin.addCases (motive:=fun j=>Fin.natAdd 1 i≠j→dot (D (Fin.natAdd 1 i)) (D j)≤0) ?_ ?_ j
          · intro _ _;simpa only [D,joinVectors,Fin.addCases_left,Fin.addCases_right] using xPol i
          · intro k ne;simpa only [D,joinVectors,Fin.addCases_right] using off i k (fun E=>ne (congrArg (Fin.natAdd 1) E))
      cases d with
      | zero =>
        exfalso
        have eq : (n+e)+(1+b)=(n+7)+1 := by omega
        have JI := AwgnFieldProjection.independent_orthogonal_join Head D HI BI DN
        have J := AwgnFieldProjection.ambient_dimension_bound _ JI
        omega
      | succ d =>
        have DD : (n+e)+(d+(1+b))=n+7 := by omega
        have H := finite_score_target_after_independent_polar_drop DD Head HI (fun t i=>Z t (F i)) y D yN DN BI nn DP
          (fun i j _=>yz i j)
        simpa only [show 1+f-(d+1)=f-d by omega] using H
    · exact Or.inr (Or.inr ⟨Ωz,c,c0,xe,cp,sep,fun i ip j=>
        polar_guard_blocks_every_positive_coordinate V c (y j) x c0 xe (fun k=>yPol k j)
          (by rw [dot_comm];exact yB j) i ip⟩)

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
