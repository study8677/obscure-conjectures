import AWGNIndexedRegularSingularBlockGeneral
import AWGNEighthFivePairSingletonLabels
import AWGNPairRegularMixedGauges

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum codeGram IndexedRank OriginData orthogBlocks VectorBlock CoordinateIndependent countSites)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos div_mul_cancel)

theorem independent_scaled_gram_pullback {a d e : Nat} (X : Fin a→Fin d→R) (Y : Fin a→Fin e→R)
    (u : Fin a→R) (up : ∀ i,0<u i) (G : ∀ i j,dot (X i) (X j)=(u i*u j)*dot (Y i) (Y j))
    (yi : CoordinateIndependent Y) : CoordinateIndependent X := by
  intro c h i
  let e := fun j=>c j*u j
  have H := (AwgnFieldProjection.codeGram_kernel_iff X c).mpr h
  have P j : AwgnFieldProjection.matVec (codeGram Y) e j=0 := by
    have Z := H j
    change finSum (fun i=>dot (X j) (X i)*c i)=0 at Z
    have eq : (fun i=>dot (X j) (X i)*c i)=(fun i=>u j*(dot (Y j) (Y i)*e i)) := by
      funext i
      rw [G]
      dsimp [e]
      grind only
    rw [eq,AwgnFieldProjection.finSum_scale] at Z
    have U := div_mul_cancel (a:=1) (show u j≠0 by have h:=up j;grind only)
    change finSum (fun i=>dot (Y j) (Y i)*e i)=0
    have F := congrArg (fun x:R=>x*(1/u j)) Z
    grind only
  have Z := yi e ((AwgnFieldProjection.codeGram_kernel_iff Y e).mp P) i
  change c i*u i=0 at Z
  have U := div_mul_cancel (a:=1) (show u i≠0 by have h:=up i;grind only)
  have Q := congrArg (fun x:R=>x*(1/u i)) Z
  grind only

set_option maxHeartbeats 6400000 in
theorem eighth_pair_three_regular_labels {m d : Nat}
    (H : List (CentroidBlock m)) (Hn : H.Nodup) (v : CentroidBlock m→Fin d→R)
    (y : Fin H.length→Fin 4→R) (u : Fin H.length→R) (up : ∀ i,0<u i)
    (gram : ∀ i j,dot (v (H.get i)) (v (H.get j))=dot (y i) (y j))
    (unit : ∀ i,dot (fun j=>y i j/u i) (fun j=>y i j/u i)=1)
    (nonac : ∀ i j,i≠j→dot (fun k=>y i k/u i) (fun k=>y j k/u j)≤0)
    {L : List (VectorBlock R 4)} {O : OriginData (fun i j=>y i j/u i) L}
    (C : IndexedRank (fun i j=>y i j/u i) O)
    (full : O.flatten.Perm (List.finRange H.length)) (ort : L.Pairwise orthogBlocks)
    (E : VectorBlock R 4) (es : C.singularBlocks=[E]) (e2 : E.count=2)
    (r3 : countSites C.regularBlocks=3) :
    ∃ A : Fin 2→CentroidBlock m,∃ B : Fin 3→CentroidBlock m,
      (∀ i,A i∈H) ∧ (∀ i,B i∈H) ∧ Function.Injective (pairRegularSites A B) ∧
      (∀ i j,B i≠A j) ∧ CoordinateIndependent (fun i=>v (B i)) ∧
      (∀ i j,i≠j→dot (v (B i)) (v (B j))≤0) ∧ (∀ i,dot (v (A 0)) (v (B i))=0) ∧
      dot (v (A 1)) (v (A 0))<0 ∧ ∃ c : R,0<c ∧ ∀ j,v (A 1) j= -(c*v (A 0) j) := by
  obtain ⟨p,q,pq,dp,qi,orth⟩ := indexed_extract_regular_singular_block_general C full ort E es e2 r3
  let ix := pairRegularSites p q
  have ih : Function.Injective ix := pq
  let A := fun i=>H.get (p i)
  let B := fun i=>H.get (q i)
  let Y := fun i j=>y i j/u i
  have sx i : (fun j=>u i*Y i j)=y i := by
    funext j
    have D := div_mul_cancel (a:=y i j) (show u i≠0 by have J:=up i;grind only)
    dsimp [Y]
    grind only
  have g i j : dot (v (H.get i)) (v (H.get j))=(u i*u j)*dot (Y i) (Y j) := by
    rw [gram,←sx i,←sx j,dot_scale_left_real,dot_scale_right_real]
    grind only
  have pi : Function.Injective p := by
    intro i j e
    have eq : ix (pairRegularA i)=ix (pairRegularA j) := by simpa only [ix,pairRegular_A] using e
    have V := congrArg Fin.val (ih eq)
    change i.val=j.val at V
    exact Fin.ext V
  have qj : Function.Injective q := by
    intro i j e
    have eq : ix (pairRegularB i)=ix (pairRegularB j) := by simpa only [ix,pairRegular_B] using e
    have V := congrArg Fin.val (ih eq)
    change 2+i.val=2+j.val at V
    exact Fin.ext (by omega)
  obtain ⟨opp,c,cp,rel⟩ := labelled_two_ray_opposite_geometry (fun i=>v (A i)) (fun i=>Y (p i)) (fun i=>u (p i))
    (fun i=>up _) (fun i j=>g _ _) (fun i=>unit _) (nonac _ _ (fun e=>by have E:=pi e;omega)) dp
  have src i : pairRegularSites A B i=H.get (ix i) := by
    refine Fin.addCases (motive:=fun i=>pairRegularSites A B i=H.get (ix i)) ?_ ?_ i
    · intro i;change pairRegularSites A B (pairRegularA i)=H.get (ix (pairRegularA i))
      simp only [ix,pairRegular_A,A]
    · intro i;change pairRegularSites A B (pairRegularB i)=H.get (ix (pairRegularB i))
      simp only [ix,pairRegular_B,B]
  have inj : Function.Injective (pairRegularSites A B) := by
    intro i j e
    rw [src,src] at e
    exact ih (nodup_list_get_inj Hn _ _ e)
  refine ⟨A,B,(fun _=>H.get_mem _),(fun _=>H.get_mem _),inj,?_,
    independent_scaled_gram_pullback (fun i=>v (B i)) (fun i=>Y (q i)) (fun i=>u (q i))
      (fun _=>up _) (fun i j=>g _ _) qi,?_,?_,opp,c,cp,rel⟩
  · intro i j h
    have e : pairRegularSites A B (pairRegularB i)=pairRegularSites A B (pairRegularA j) := by
      simpa only [pairRegular_B,pairRegular_A] using h
    have h := congrArg Fin.val (inj e)
    change 2+i.val=j.val at h
    have J := j.isLt
    omega
  · intro i j ne
    change dot (v (H.get (q i))) (v (H.get (q j)))≤0
    rw [g]
    have K := nonac (q i) (q j) (fun h=>ne (qj h))
    have H := mul_nonneg (le_of_lt (mul_pos (up (q i)) (up (q j)))) (show 0≤ -(dot (Y (q i)) (Y (q j))) by grind only)
    grind only
  · intro i
    change dot (v (H.get (p 0))) (v (H.get (q i)))=0
    rw [g,orth,AwgnFieldToolkit.mul_zero]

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
