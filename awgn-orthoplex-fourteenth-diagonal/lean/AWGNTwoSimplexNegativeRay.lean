import AWGNSimplexCoveringCompact
import AWGNCompactNegativeRayRoutes
import AWGNPhysicalMixedFrameLimitGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt div_mul_cancel)

set_option maxHeartbeats 12500000 in
theorem two_simplexes_regular_negative_ray {m n f a b : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin (a+1)→CentroidBlock m) (B : Fin (b+1)→CentroidBlock m) (D : CentroidBlock m) (F : Fin f→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (dg : good D) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (ba : ∀ i j,B i≠A j) (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (da : ∀ i,D≠A i) (db : ∀ i,D≠B i) (df : ∀ i,D≠F i)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+4)→R)
    (az : ∀ i,ω (A i)=0) (bz : ∀ i,ω (B i)=0) (dz : ω D=0)
    (l : Fin (a+1)→R) (lp : ∀ i,0<l i) (lz : coordinates (fun i=>v (A i)) l=(fun _=>0))
    (r : Fin (b+1)→R) (rp : ∀ i,0<r i) (rz : coordinates (fun i=>v (B i)) r=(fun _=>0))
    (dp : 0<dot (v D) (v D)) (AD : ∀ i,dot (v (A i)) (v D)=0) (BD : ∀ i,dot (v (B i)) (v D)=0)
    (span : ∀ y : Fin (n+4)→R,(∀ i,dot (W0 i) y=0)→(∀ i,dot (v (A i)) y=0)→
      (∀ i,dot (v (B i)) y=0)→dot (v D) y=0→y=(fun _=>0))
    (pa : SimplexCompactCovering W W0 Z o good A s K S v id)
    (pb : SimplexCompactCovering W W0 Z o good B s K S v id)
    (y : Fin f→Fin (n+4)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let U := fun t=>coordinates (fun i=>Z t (A i)) (pa.α t)
    let V := fun t=>coordinates (fun i=>Z t (B i)) (pb.α t)
    let Raw : Nat→Fin (f+2)→Fin (n+4)→R := fun t=>Fin.cases (U t) (Fin.cases (V t) (fun i=>Z t (F i)))
    HasTargetDotEdges (f+2) Raw ∨
      ((pa.weight=0 ∧ (∃ c:R,0<c ∧ ∀ j,pa.val j= -(c*v D j)) ∧ 0<pb.weight ∧
        (∀ j,pb.val j=0) ∧ ∀ i j,y i j=0) ∨
      (pb.weight=0 ∧ (∃ c:R,0<c ∧ ∀ j,pb.val j= -(c*v D j)) ∧ 0<pa.weight ∧
        (∀ j,pa.val j=0) ∧ ∀ i j,y i j=0)) := by
  intro inv wl vl U V Raw
  let P := fun t=>orthogonalResidual (fun i=>W t (pa.p i)) (pa.h t) (U t)
  let Qr := fun t=>orthogonalResidual (fun i=>W t (pb.p i)) (pb.h t) (V t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
  let u := fun t=>compactSiteWeight (fun _ : Fin 1=>Qr t) 0
  let Proj : Nat→Fin (f+2)→Fin (n+4)→R := fun t=>Fin.cases (P t) (Fin.cases (Qr t) (fun i=>Z t (F i)))
  let Lim : Fin (f+2)→Fin (n+4)→R := Fin.cases pa.val (Fin.cases pb.val y)
  let scale : Nat→Fin (f+2)→R := fun t=>Fin.cases (w t) (Fin.cases (u t) (fun _=>1))
  let Wgt : Fin (f+2)→R := Fin.cases pa.weight (Fin.cases pb.weight (fun _=>1))
  let jA : Fin (f+2) := 0
  let jB : Fin (f+2) := (0:Fin (f+1)).succ
  let jF (i : Fin f) : Fin (f+2) := i.succ.succ
  have gg := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have dn := gg.2.1 D dg (v D) (fun t=>inv t D)
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (vl D dg)
  have cap := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have extPolar (C : CentroidBlock m) (cg : good C) (cz : ω C=0)
      (Y : Fin f→Fin (n+4)→R) (YL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (Y i j))
      (disc : ∀ i,C≠F i) i : dot (v C) (Y i)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z t C) (fun t=>Z t (F i))
      (fun t=>inv t C) _ _ K (fun _=>le_of_lt (compact_weight_positive _ _))
      (by simpa only [cz] using wl C cg) (vl C cg) (YL i) (fun t=>cap _ _ _ cg (fg i) (disc i))
  have extA C (cg : good C) (cz : ω C=0) (ca : ∀ i,C≠A i) : dot (v C) pa.val≤0 := by
    rw [dot_comm]
    exact compact_polar_from_relative_scores U P (fun t=>Z t C) w (fun t=>inv t C) pa.e K pa.weight 0 pa.val (v C)
      pa.weightL (by simpa only [cz] using wl C cg) (by simp only [AwgnFieldToolkit.mul_zero])
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      pa.eL pa.valL (vl C cg) (fun t=>(pa.ext t C cg ca).1) (fun t=>(pa.ext t C cg ca).2)
  have extB C (cg : good C) (cz : ω C=0) (cb : ∀ i,C≠B i) : dot (v C) pb.val≤0 := by
    rw [dot_comm]
    exact compact_polar_from_relative_scores V Qr (fun t=>Z t C) u (fun t=>inv t C) pb.e K pb.weight 0 pb.val (v C)
      pb.weightL (by simpa only [cz] using wl C cg) (by simp only [AwgnFieldToolkit.mul_zero])
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      pb.eL pb.valL (vl C cg) (fun t=>(pb.ext t C cg cb).1) (fun t=>(pb.ext t C cg cb).2)
  have norm i j : dot (W0 j) (Lim i)=0 := Fin.cases (pa.Wval j)
    (fun k=>Fin.cases (pb.Wval j) (fun i=>gg.2.2 _ (fg i) (y i) (yL i) j) k) i
  have ga j i : dot (v (A j)) (Lim i)=0 :=
    Fin.cases (pa.Aval j)
      (fun k=>Fin.cases
        (positive_dependency_polar_is_orthogonal (fun i=>v (A i)) l lp lz pb.val
          (fun i=>extB _ (ag i) (az i) (fun j=>Ne.symm (ba j i))) j)
        (fun k=>positive_dependency_polar_is_orthogonal (fun i=>v (A i)) l lp lz (y k)
          (fun i=>extPolar _ (ag i) (az i) y yL (fun j=>Ne.symm (fa j i)) k) j) k) i
  have gb j i : dot (v (B j)) (Lim i)=0 :=
    Fin.cases (positive_dependency_polar_is_orthogonal (fun i=>v (B i)) r rp rz pa.val
      (fun i=>extA _ (bg i) (bz i) (ba i)) j)
      (fun k=>Fin.cases (pb.Aval j)
        (fun k=>positive_dependency_polar_is_orthogonal (fun i=>v (B i)) r rp rz (y k)
          (fun i=>extPolar _ (bg i) (bz i) y yL (fun j=>Ne.symm (fb j i)) k) j) k) i
  let c := fun i=>dot (v D) (Lim i)/dot (v D) (v D)
  have cq i : c i*dot (v D) (v D)=dot (v D) (Lim i) :=
    div_mul_cancel (show dot (v D) (v D)≠0 by grind only)
  have leq i j : Lim i j=c i*v D j := by
    let e := fun j=>Lim i j-c i*v D j
    have z E (h : dot E (Lim i)=0) (l : dot E (v D)=0) : dot E e=0 := by
      dsimp only [e]
      rw [AwgnFieldProjection.dot_sub,dot_scale_right_real,h,l,AwgnFieldToolkit.mul_zero]
      grind only
    have oz : dot (v D) e=0 := by
      dsimp only [e]
      rw [AwgnFieldProjection.dot_sub,dot_scale_right_real,cq]
      grind only
    have H := congrFun (span e (fun j=>z _ (norm i j) (dn j)) (fun j=>z _ (ga j i) (AD j))
      (fun j=>z _ (gb j i) (BD j)) oz) j
    dsimp [e] at H
    grind only
  have c0 i : c i≤0 := by
    have P : dot (v D) (Lim i)≤0 :=
      Fin.cases (extA D dg dz da) (fun k=>Fin.cases (extB D dg dz db) (extPolar D dg dz y yL df) k) i
    by_cases H : c i≤0
    · exact H
    · have V := AwgnFieldToolkit.mul_pos (show 0<c i by grind only) dp
      rw [cq] at V
      grind only
  have gn t i : 0<scale t i := Fin.cases (compact_weight_positive _ _)
    (fun j=>Fin.cases (compact_weight_positive _ _) (fun _=>by change (0:R)<1;grind only) j) i
  have g0 i : 0≤Wgt i := Fin.cases pa.weight0 (fun j=>Fin.cases pb.weight0 (fun _=>by change (0:R)≤1;grind only) j) i
  have gL i : RealConverges (fun t=>scale t i) (Wgt i) := Fin.cases pa.weightL (fun j=>Fin.cases pb.weightL (fun _=>limit_const 1) j) i
  have PL i j : RealConverges (fun t=>scale t i*Proj t i j) (c i*v D j) := by
    rw [←leq]
    refine Fin.cases (pa.valL j) (fun i=>?_) i
    refine Fin.cases (pb.valL j) (fun i=>?_) i
    change RealConverges (fun t=>(1:R)*Z t (F i) j) (y i j)
    simpa only [Lean.Grind.Semiring.one_mul] using yL i j
  have gz i : Wgt i=0→c i≠0 := by
    intro h z
    have Z : Lim i=(fun _=>0) := funext (fun j=>by rw [leq,z,AwgnFieldToolkit.zero_mul])
    have C : coordSize (Lim i)=0 := by rw [Z];simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
    revert h C
    refine Fin.cases (motive:=fun i=>Wgt i=0→coordSize (Lim i)=0→False) (fun h C=>?_) (fun i=>?_) i
    · have J := pa.mass
      change pa.weight=0 at h
      change coordSize pa.val=0 at C
      rw [h,C] at J
      grind only
    · refine Fin.cases (motive:=fun i=>Wgt i.succ=0→coordSize (Lim i.succ)=0→False) (fun h C=>?_) (fun i h _=>?_) i
      · have J := pb.mass
        change pb.weight=0 at h
        change coordSize pb.val=0 at C
        rw [h,C] at J
        grind only
      · change (1:R)=0 at h
        grind only
  have rAB := covering_simplex_relative_cross pa pb bg ba fr.2.1
  have rAF i := covering_simplex_external_relative pa (F i) (fg i) (fa i)
  have rBF i := covering_simplex_external_relative pb (F i) (fg i) (fb i)
  have rel i j : i≠j→RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Proj t i) (Proj t j)) K := by
    refine Fin.cases ?_ (fun i=>?_) i
    · refine Fin.cases (fun h=>False.elim (h rfl)) (fun j _=>?_) j
      exact Fin.cases rAB rAF j
    · refine Fin.cases (fun _=>?_) (fun j=>?_) j
      · exact Fin.cases (relative_score_tail_swap_dot _ _ _ _ K rAB) (fun i=>relative_score_tail_swap_dot _ _ _ _ K (rAF i)) i
      · refine Fin.cases (fun h=>?_) (fun i h=>?_) i
        · revert h
          refine Fin.cases (fun h=>False.elim (h rfl)) (fun j _=>rBF j) j
        · revert h
          refine Fin.cases (fun _=>relative_score_tail_swap_dot _ _ _ _ K (rBF i)) (fun j ne=>?_) j
          have C := fun t=>cap t _ _ (fg i) (fg j) (fun e=>ne (congrArg (fun i : Fin f=>i.succ.succ) (fi e)))
          exact ⟨C,fun _=>0,fun _=>0,fun _=>AwgnFieldToolkit.le_refl,fun _=>AwgnFieldToolkit.le_refl,
            limit_const 0,limit_const 0,fun t=>by
              simp only [Raw,Proj,Fin.cases_succ]
              unfold realAbs
              split <;> grind only⟩
  rcases compact_negative_ray_routes Raw Proj K scale Wgt c (v D) dp gn g0 c0 gz gL PL rel with ⟨_,h⟩|⟨i,iw,ic,other⟩
  · classical
    left
    let I := List.finRange (f+2)
    let P := withinList I
    have ne e (em : e∈P) : e.1≠e.2 := (within_pair_mem I e em).2.2 (List.nodup_finRange _)
    let S := fun (e : Fin (f+2)×Fin (f+2))=>if eN : e.1≠e.2 then Classical.choose (h _ _ eN) else 0
    have lim e (em : e∈P) : RealConverges (fun t=>dot (Raw t e.1) (Raw t e.2)) (S e) := by
      simpa only [S,dite_eq_left (ne e em)] using (Classical.choose_spec (h _ _ (ne e em))).2
    have z0 : 0≤realListSum P S := PlanarAux.planar_fold_nonneg P _ (fun e em=>by
      simpa only [S,dite_eq_left (ne e em)] using (Classical.choose_spec (h _ _ (ne e em))).1)
    have n : (f+2)*(f+2-1)≤2*P.length := by
      have H := within_list_count I
      have E : I.length=f+2 := List.length_finRange
      rw [E] at H
      change (f+2)*(f+2-1)≤2*(withinList I).length
      simpa only [Nat.mul_sub,Nat.mul_one] using (show (f+2)*(f+2)-(f+2)≤2*(withinList I).length by omega)
    exact ⟨P,n,within_oriented_unique I (List.nodup_finRange _),ne,S,lim,z0⟩
  · right
    have neqF i : jF i≠jA ∧ jF i≠jB := by
      constructor <;> intro h <;> have H := congrArg Fin.val h <;> dsimp [jF,jA,jB] at H <;> omega
    have neqBA : jB≠jA := by intro h;have H:=congrArg Fin.val h;dsimp [jB,jA] at H;omega
    have shape : i=jA ∨ i=jB := by
      revert iw
      refine Fin.cases (fun _=>Or.inl rfl) (fun i=>?_) i
      refine Fin.cases (fun _=>Or.inr rfl) (fun j h=>?_ ) i
      change (1:R)=0 at h
      grind only
    obtain rfl|rfl := shape
    · left
      have p := other jB neqBA
      refine ⟨iw,⟨-(c jA),by grind only,fun j=>?_⟩,p.1,fun j=>?_,fun i j=>?_⟩
      · have H := leq jA j;change pa.val j=_ at H;grind only
      · have H := leq jB j;change pb.val j=_ at H;rw [p.2,AwgnFieldToolkit.zero_mul] at H;exact H
      · have H := leq (jF i) j;change y i j=_ at H;rw [(other _ (neqF i).1).2,AwgnFieldToolkit.zero_mul] at H;exact H
    · right
      have p := other jA (Ne.symm neqBA)
      refine ⟨iw,⟨-(c jB),by grind only,fun j=>?_⟩,p.1,fun j=>?_,fun i j=>?_⟩
      · have H := leq jB j;change pb.val j=_ at H;grind only
      · have H := leq jA j;change pa.val j=_ at H;rw [p.2,AwgnFieldToolkit.zero_mul] at H;exact H
      · have H := leq (jF i) j;change y i j=_ at H;rw [(other _ (neqF i).2).2,AwgnFieldToolkit.zero_mul] at H;exact H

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
