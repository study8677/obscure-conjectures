import AWGNPairSingletonOpposedGuardPacket

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 21000000 in
theorem double_divergent_pair_regular_target_edges {m n f : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A B : Fin 2→CentroidBlock m) (D E : CentroidBlock m) (F : Fin f→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (dg : good D) (eg : good E) (fg : ∀ i,good (F i))
    (ai : Function.Injective A) (bi : Function.Injective B) (ba : ∀ i j,B i≠A j)
    (da : ∀ i,D≠A i) (db : ∀ i,D≠B i) (ea : ∀ i,E≠A i) (eb : ∀ i,E≠B i) (de : D≠E)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fd : ∀ i,F i≠D) (fe : ∀ i,F i≠E)
    (F0 : ∀ i j,RealConverges (fun t=>Z t (F i) j) 0)
    (v : CentroidBlock m→Fin (n+4)→R) (ω : CentroidBlock m→R)
    (az : ∀ i,ω (A i)=0) (bz : ∀ i,ω (B i)=0) (dz : ω D=0) (ez : ω E=0)
    (pa : PairCoveringCompactOnFour W W0 Z o good A s K S v id)
    (pb : PairCoveringCompactOnFour W W0 Z o good B s K S v id)
    (cA cB : R) (cAp : 0<cA) (cBp : 0<cB)
    (oppA : ∀ j,v (A 1) j= -(cA*v (A 0) j)) (oppB : ∀ j,v (B 1) j= -(cB*v (B 0) j))
    (lA lB : Fin 2→R) (lpA : ∀ i,0<lA i) (lpB : ∀ i,0<lB i)
    (lzA : coordinates (fun j=>v (A j)) lA=(fun _=>0)) (lzB : coordinates (fun j=>v (B j)) lB=(fun _=>0))
    (wa : pa.weight=0) (wb : pb.weight=0)
    (r r' : R) (rp : 0<r) (rp' : 0<r')
    (pv : ∀ j,pa.val j= -(r*v D j)) (qv : ∀ j,pb.val j= -(r'*v E j))
    (aP : 0<dot (v (A 0)) (v (A 0))) (bP : 0<dot (v (B 0)) (v (B 0)))
    (dP : 0<dot (v D) (v D)) (eP : 0<dot (v E) (v E))
    (abv : dot (v (A 0)) (v (B 0))=0) (dev : dot (v D) (v E)=0)
    (adv : dot (v (A 0)) (v D)=0) (aev : dot (v (A 0)) (v E)=0)
    (bdv : dot (v (B 0)) (v D)=0) (bev : dot (v (B 0)) (v E)=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ E,good E→RealConverges (fun t=>inv t E) (ω E)) →
    (∀ E,good E→∀ j,RealConverges (fun t=>inv t E*Z t E j) (v E j)) →
    ∃ σ : Nat→Nat, StrictSteps σ ∧ ∃ α β : Nat→Fin 3→R,
      (∀ t i,0<α t i) ∧ (∀ t,finSum (α t)=1) ∧
      (∀ t i,0<β t i) ∧ (∀ t,finSum (β t)=1) ∧
      HasTargetDotEdges (f+2) (fun t=>Fin.cases
        (coordinates (fun i=>Z (σ t) (appendReservedOwner A D i)) (α t))
        (Fin.cases (coordinates (fun i=>Z (σ t) (appendReservedOwner B E i)) (β t)) (fun i=>Z (σ t) (F i)))) := by
  intro inv invL vl
  let Ax : Fin 2→Fin (n+4)→R := Fin.cases (v (A 0)) (fun _ : Fin 1=>v (B 0))
  let Reg : Fin 2→Fin (n+4)→R := Fin.cases (v D) (fun _ : Fin 1=>v E)
  have indep (x y : Fin (n+4)→R) (xp : 0<dot x x) (yp : 0<dot y y) (xy : dot x y=0) :
      CoordinateIndependent (Fin.cases x (fun _ : Fin 1=>y)) := by
    change CoordinateIndependent (joinVectors (fun _ : Fin 1=>x) (fun _ : Fin 1=>y))
    exact AwgnFieldProjection.independent_orthogonal_join _ _ (one_row_independent_of_positive _ xp)
      (one_row_independent_of_positive _ yp) (fun _ _=>xy)
  have AR i j : dot (Ax i) (Reg j)=0 := Fin.cases (motive:=fun i=>dot (Ax i) (Reg j)=0)
    (Fin.cases (motive:=fun j=>dot (Ax 0) (Reg j)=0) adv (fun _=>aev) j)
    (fun i=>Fin.cases (motive:=fun j=>dot (Ax i.succ) (Reg j)=0) bdv (fun _=>bev) j) i
  let Ref := joinVectors Ax Reg
  have RI : CoordinateIndependent Ref := AwgnFieldProjection.independent_orthogonal_join _ _
    (indep _ _ aP bP abv) (indep _ _ dP eP dev) AR
  have GL := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have nor D (dg : good D) i : dot (W0 i) (v D)=0 :=
    GL.2.1 D dg _ (fun t=>inv t D) (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (vl D dg) i
  have RW i j : dot (W0 i) (Ref j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (Ref j)=0)
    (fun a=>by simp only [Ref,joinVectors,Fin.addCases_left];exact Fin.cases (nor _ (ag 0) i) (fun _=>nor _ (bg 0) i) a)
    (fun b=>by simp only [Ref,joinVectors,Fin.addCases_right];exact Fin.cases (nor _ dg i) (fun _=>nor _ eg i) b) j
  have kill x (xW : ∀ i,dot (W0 i) x=0) (a0 : dot (v (A 0)) x=0) (b0 : dot (v (B 0)) x=0)
      (d0 : dot (v D) x=0) (e0 : dot (v E) x=0) : x=(fun _ : Fin (n+4)=>0) := by
    apply funext
    exact reblend_full_head_finite_zero (n:=n) (h:=4) rfl W0 Ref RI GL.1 RW x xW
      (fun j=>Fin.addCases (motive:=fun j=>dot (Ref j) x=0)
        (fun a=>by simp only [Ref,joinVectors,Fin.addCases_left];exact Fin.cases a0 (fun _=>b0) a)
        (fun b=>by simp only [Ref,joinVectors,Fin.addCases_right];exact Fin.cases d0 (fun _=>e0) b) j)
  let pbS := simplex_covering_from_opposite_pair pb cB oppB
  obtain ⟨σ,ss,α,αp,αm,G1⟩ := fixed_pair_singleton_opposed_guard_packet W W0 WL Z o good s K H Q S G K0 sp fr
    A B D E ag bg dg eg ai da ba (fun i=>Ne.symm (db i)) ea (Ne.symm de) v ω bz dz ez pa pbS cA cAp oppA lB lpB lzB wa wb
    r r' rp rp' pv qv aP dP adv (fun x w a d b e=>kill x w a (b 0) d e) invL vl
  let L := fun (X : Nat→R) (c : R) (h : RealConverges X c)=>limit_along_strict_steps X c h σ ss
  let fσ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G σ ss fr
  let paS := (simplex_covering_from_opposite_pair pa cA oppA).rebase σ ss
  let pb' := pb.rebase σ ss
  obtain ⟨τ,ts,β,βp,βm,G2⟩ := fixed_pair_singleton_opposed_guard_packet
    (fun t=>W (σ t)) W0 (fun i j=>L _ _ (WL i j)) (fun t=>Z (σ t)) o good (fun t=>s (σ t)) K H Q S G
    K0 (fun t=>sp _) fσ B A E D bg ag eg dg bi eb (fun i j=>Ne.symm (ba j i)) (fun i=>Ne.symm (ea i)) db de
    v ω az ez dz pb' paS cB cBp oppB lA lpA lzA wb wa
    r' r rp' rp qv pv bP eP bev (fun x w b e a d=>kill x w (a 0) b d e)
    (fun D g=>L _ _ (invL D g)) (fun D g j=>L _ _ (vl D g j))
  let ψ := fun t=>σ (τ t)
  have ps : StrictSteps ψ := strict_steps_compose_sequences σ τ ss ts
  let P := (Classical.choice G1).along τ ts
  let Rr := Classical.choice G2
  let A' := appendReservedOwner A D
  let B' := appendReservedOwner B E
  have disA C (ca : ∀ i,C≠A i) (cd : C≠D) j : C≠A' j :=
    Fin.addCases (m:=2) (n:=1) (motive:=fun j=>C≠A' j)
      (fun j=>by simpa only [A',append_reserved_owner_left] using ca j)
      (fun j=>by simpa only [A',append_reserved_owner_right] using cd) j
  have Bg i : good (B' i) := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>good (B' i))
    (fun i=>by simpa only [B',append_reserved_owner_left] using bg i)
    (fun _=>by simpa only [B',append_reserved_owner_right] using eg) i
  have dis i j : B' i≠A' j := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>B' i≠A' j)
    (fun i=>by simpa only [B',append_reserved_owner_left] using disA _ (ba i) (Ne.symm (db i)) j)
    (fun _=>by simpa only [B',append_reserved_owner_right] using disA _ ea (Ne.symm de) j) i
  have FB i j : F i≠B' j := Fin.addCases (m:=2) (n:=1) (motive:=fun j=>F i≠B' j)
    (fun j=>by simpa only [B',append_reserved_owner_left] using fb i j)
    (fun _=>by simpa only [B',append_reserved_owner_right] using fe i) j
  exact ⟨ψ,ps,fun t=>α (τ t),β,(fun t=>αp _),(fun t=>αm _),βp,βm,
    two_zero_merged_blocks_target_dot_edges (fun t=>W (ψ t)) (fun t=>Z (ψ t)) o good (fun t=>s (ψ t))
      (fun t=>sp _) K S A' B' F fg Bg dis (fun i=>disA _ (fa i) (fd i)) FB
      (fun i j=>limit_along_strict_steps _ _ (F0 i j) ψ ps) (fun t=>α (τ t)) β (fun t i=>le_of_lt (βp t i)) βm P Rr⟩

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
