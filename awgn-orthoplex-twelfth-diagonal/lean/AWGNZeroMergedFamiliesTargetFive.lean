import AWGNZeroMergedBlocksTargetEdges
import AWGNPairCoveringSynchronizationFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

def PairCoveringCompactOnFive.toZeroMerged {m n : Nat}
    {W : Nat→Fin n→Fin (n+5)→R} {W0 : Fin n→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {A : Fin 2→CentroidBlock m} {s : Nat→R} {K S : R} {v : CentroidBlock m→Fin (n+5)→R}
    (pb : PairCoveringCompactOnFive W W0 Z o good A s K S v id)
    (sp : ∀ t,0<s t) (wp : 0<pb.weight) (vz : ∀ j,pb.val j=0) :
    ZeroMergedBlockCrossPacket W Z o good s K S A pb.α := by
  let b := fun t=>s t*pb.b t
  let c := fun t=>s t*s t*pb.coef t
  refine ⟨pb.r,pb.p,pb.loc,pb.po,pb.h,?_,pb.e,b,c,pb.e0,?_,?_,pb.eL,?_,pb.coefL,pb.ext,pb.axis,?_⟩
  · intro j
    have H := recovery_limit_when_weight_positive _ _ _ _ wp pb.weightL (pb.valL j)
    have E : pb.val j/pb.weight=0 := by rw [vz];grind only
    simpa only [E,id] using H
  · exact fun t=>mul_nonneg (le_of_lt (sp t)) (pb.b0 t)
  · exact fun t=>mul_nonneg (mul_nonneg (le_of_lt (sp t)) (le_of_lt (sp t))) (pb.coef0 t)
  · have e t : b t/s t=pb.b t := by
      have h := AwgnFieldToolkit.div_mul_cancel (a:=b t) (show s t≠0 by have H:=sp t;grind only)
      dsimp only [b] at *
      grind only
    simpa only [e] using pb.bL
  · intro t i
    have q := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (pb.budget t i) (le_of_lt (sp t))
    dsimp only [c]
    have q' : s t*realAbs (projectionCoefficients (fun i=>W t (pb.p i)) (pb.h t)
        (coordinates (fun i=>Z t (A i)) (pb.α t)) i)≤s t*(s t*pb.coef t*pb.α t (pb.loc i)) := q
    grind only

theorem zero_merged_block_external_score_zero {m n d a : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R}
    {K S : R} {A : Fin a→CentroidBlock m} {α : Nat→Fin a→R}
    (P : ZeroMergedBlockCrossPacket W Z o good s K S A α)
    (F : CentroidBlock m) (fg : good F) (fa : ∀ i,F≠A i)
    (F0 : ∀ j,RealConverges (fun t=>Z t F j) 0) :
    RealConverges (fun t=>dot (coordinates (fun i=>Z t (A i)) (α t)) (Z t F)) 0 := by
  let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
  let X := fun t=>orthogonalResidual (fun i=>W t (P.p i)) (P.hp t) (U t)
  have Rel : RelativeScoreTail (fun t=>dot (U t) (Z t F)) (fun t=>dot (X t) (Z t F)) K :=
    ⟨fun t=>(P.ext t _ fg fa).1,P.loss,fun _=>0,P.loss0,fun _=>AwgnFieldToolkit.le_refl,
      P.lossL,limit_const 0,fun t=>by rw [AwgnFieldToolkit.add_zero];exact (P.ext t _ fg fa).2⟩
  have dotL := limit_dot _ _ _ _ P.simpZero F0
  apply relative_score_tail_limit Rel
  simpa only [AwgnFieldProjection.dot_zero_right] using dotL

theorem two_zero_merged_block_cross_score_zero {m n d a b : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R}
    {K S : R} {A : Fin a→CentroidBlock m} {B : Fin b→CentroidBlock m}
    {α : Nat→Fin a→R} {β : Nat→Fin b→R}
    (sp : ∀ t,0<s t) (bg : ∀ i,good (B i)) (ba : ∀ i j,B i≠A j)
    (β0 : ∀ t i,0≤β t i) (βm : ∀ t,finSum (β t)=1)
    (L : ZeroMergedBlockCrossPacket W Z o good s K S A α)
    (Rr : ZeroMergedBlockCrossPacket W Z o good s K S B β) :
    RealConverges (fun t=>dot (coordinates (fun i=>Z t (A i)) (α t))
      (coordinates (fun i=>Z t (B i)) (β t))) 0 := by
  let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
  let V := fun t=>coordinates (fun i=>Z t (B i)) (β t)
  let P := fun t=>orthogonalResidual (fun i=>W t (L.p i)) (L.hp t) (U t)
  let Q := fun t=>orthogonalResidual (fun i=>W t (Rr.p i)) (Rr.hp t) (V t)
  have be t : s t*(L.axis t/s t)=L.axis t := by
    have h := AwgnFieldToolkit.div_mul_cancel (a:=L.axis t) (show s t≠0 by have X:=sp t;grind only)
    grind only
  have UV : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t)) K := by
    let Y := fun t i=>Z t (B i)
    let T := fun t i=>W t (Rr.p i)
    let coeff := fun t=>projectionCoefficients (T t) (Rr.hp t) (V t)
    apply scaled_two_owner_external_cross_tail U P Y β β0 βm T coeff Rr.loc K S
      L.loss s (fun t=>L.axis t/s t) Rr.coeff L.loss0 sp
      (fun t=>frame_div_nonnegative _ _ (L.axis0 t) (sp t)) Rr.coeff0 L.lossL L.axisL Rr.coeffL
      (fun t i=>(L.ext t _ (bg i) (ba i)).1) (fun t i=>(L.ext t _ (bg i) (ba i)).2) ?_ Rr.budget
    intro t i
    rw [be,dot_comm (P t)]
    have H := L.ax t (Rr.p i) (fun j=>by rw [Rr.po];exact ba _ _)
    rwa [Rr.po] at H
  exact relative_score_tail_limit UV (by simpa only [AwgnFieldProjection.dot_zero_right] using limit_dot _ _ _ _ L.simpZero Rr.simpZero)

set_option maxHeartbeats 8000000 in
theorem zero_merged_block_family_scores {m n d h f : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R)
    (K S : R) (sp : ∀ t,0<s t) (sz : Fin h→Nat)
    (A : (i : Fin h)→Fin (sz i)→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (ag : ∀ i j,good (A i j)) (fg : ∀ i,good (F i))
    (aa : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (fa : ∀ i j a,F i≠A j a) (F0 : ∀ i j,RealConverges (fun t=>Z t (F i) j) 0)
    (α : Nat→(i : Fin h)→Fin (sz i)→R)
    (a0 : ∀ t i j,0≤α t i j) (a1 : ∀ t i,finSum (α t i)=1)
    (P : ∀ i,ZeroMergedBlockCrossPacket W Z o good s K S (A i) (fun t=>α t i)) :
    let U := fun t (i : Fin h)=>coordinates (fun j=>Z t (A i j)) (α t i)
    let M : Nat→Fin (h+f)→Fin d→R := fun t=>Fin.addCases (U t) (fun i=>Z t (F i))
    HasTargetDotEdges (h+f) M := by
  intro U M
  have AF i j : RealConverges (fun t=>dot (U t i) (Z t (F j))) 0 :=
    zero_merged_block_external_score_zero (P i) _ (fg j) (fa j i) (F0 j)
  have AA i j (ne : i≠j) : RealConverges (fun t=>dot (U t i) (U t j)) 0 :=
    two_zero_merged_block_cross_score_zero sp (ag j) (aa j i (Ne.symm ne))
      (fun t=>a0 t j) (fun t=>a1 t j) (P i) (P j)
  have all i j : i≠j→RealConverges (fun t=>dot (M t i) (M t j)) 0 := by
    refine Fin.addCases (motive:=fun i=>i≠j→RealConverges (fun t=>dot (M t i) (M t j)) 0) ?_ ?_ i
    · intro i
      refine Fin.addCases (motive:=fun j=>Fin.castAdd f i≠j→RealConverges (fun t=>dot (M t (Fin.castAdd f i)) (M t j)) 0) ?_ ?_ j
      · intro j ne
        simpa only [M,Fin.addCases_left] using AA i j (fun e=>ne (congrArg (Fin.castAdd f) e))
      · intro j _
        simpa only [M,Fin.addCases_left,Fin.addCases_right] using AF i j
    · intro i
      refine Fin.addCases (motive:=fun j=>Fin.natAdd h i≠j→RealConverges (fun t=>dot (M t (Fin.natAdd h i)) (M t j)) 0) ?_ ?_ j
      · intro j _
        simpa only [M,Fin.addCases_left,Fin.addCases_right,dot_comm (Z _ (F i))] using AF j i
      · intro j _
        simpa only [M,Fin.addCases_right,AwgnFieldProjection.dot_zero_right] using
          limit_dot _ _ _ _ (F0 i) (F0 j)
  let pairs := withinList (List.finRange (h+f))
  have ne e (em : e∈pairs) : e.1≠e.2 := (within_pair_mem _ e em).2.2 (List.nodup_finRange _)
  have count : (h+f)*(h+f-1)≤2*pairs.length := by
    have E := within_list_count (List.finRange (h+f))
    rw [List.length_finRange] at E
    change (h+f)*(h+f-1)≤2*(withinList (List.finRange (h+f))).length
    simpa only [Nat.mul_sub,Nat.mul_one] using (show (h+f)*(h+f)-(h+f)≤2*(withinList (List.finRange (h+f))).length by omega)
  exact ⟨pairs,count,within_oriented_unique (List.finRange (h+f)) (List.nodup_finRange _),ne,fun _=>0,
    (fun e mem=>all _ _ (ne e mem)),PlanarAux.planar_fold_nonneg pairs _ (fun _ _=>AwgnFieldToolkit.le_refl)⟩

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
