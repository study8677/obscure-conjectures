import AWGNPhysicalMixedFrameLimitGeometry
import AWGNPhysicalTriangleOwnerCompactPacket
import AWGNPhysicalTriangleFullNormalizer
import AWGNEighthTriangleTwoRegularLabels

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 10500000 in
theorem eighth_triangle_regular_first_dispatch {m n k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 3→CentroidBlock m) (B : Fin 2→CentroidBlock m) (F : Fin k→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (ba : ∀ i j,B i≠A j) (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (v : CentroidBlock m→Fin (n+4)→R) (ω : CentroidBlock m→R)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (l : Fin 3→R) (lp : ∀ i,0<l i) (lm : finSum l=1)
    (lz : coordinates (fun i=>v (A i)) l=(fun _=>0))
    (aff : ∀ c : Fin 3→R,finSum c=0→coordinates (fun i=>v (A i)) c=(fun _=>0)→∀ i,c i=0)
    (tind : CoordinateIndependent (fun i : Fin 2=>v (A i.succ)))
    (ab : ∀ i j,dot (v (A i)) (v (B j))=0)
    (azInput : ∀ i,ω (A i)=0)
    (bz : ∀ i,ω (B i)=0) (BI : CoordinateIndependent (fun i=>v (B i)))
    (off : ∀ i j,i≠j→dot (v (B i)) (v (B j))≤0)
    (f : Fin k→Fin (n+4)→R) (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ τ : Nat→Nat,StrictSteps τ ∧ ∃ α : Nat→Fin 3→R,
      (∀ t i,0<α t i) ∧ (∀ t,finSum (α t)=1) ∧
      let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
      (HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (fun i=>Z (τ t) (F i))) ∨
      ∃ r : Nat,∃ p : Fin r→Fin n,∃ hp : ∀ t,CoordinateIndependent (fun j=>W (τ t) (p j)),
      ∃ lam : Nat→Fin 3→R,∃ LA : Nat→R,∃ x : Fin (n+4)→R,∃ c : Fin 2→R,
        let P := fun t=>orthogonalResidual (fun j=>W (τ t) (p j)) (hp t) (U t)
        let q := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
        let den := fun t=>finSum (fun i=>lam t i*inv (τ t) (A i))
        (∀ t,0≤LA t) ∧ (∀ t i,centroidRawProfile (Z (τ t) (A i))≤LA t*α t i) ∧
        RealConverges (fun t=>s (τ t)*s (τ t)*LA t*finSum (fun i=>α t i*centroidRawProfile (Z (τ t) (A i)))) 0 ∧
        (∀ t i,0<lam t i) ∧ (∀ i,RealConverges (fun t=>lam t i) (l i)) ∧
        (∀ t,0<den t) ∧ (∀ t i,α t i=lam t i*inv (τ t) (A i)/den t) ∧
        (∀ i,dot (W0 i) x=0) ∧ RealConverges q 0 ∧ (∀ j,RealConverges (fun t=>q t*P t j) (x j)) ∧
        0<dot x x ∧ (∀ i,0≤c i) ∧ x=(fun j=> -(coordinates (fun i=>v (B i)) c j)) ∧
        (∀ i j,c i=0→0<c j→dot (v (B i)) (v (B j))=0) ∧
        (∀ i,0<c i→∀ j,dot (v (B i)) (f j)=0) ∧
        ∀ i,RelativeScoreTail (fun t=>dot (U t) (Z (τ t) (B i)))
          (fun t=>dot (P t) (Z (τ t) (B i))) K) := by
  intro inv wl vL
  have geometry := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have Fcopy := fr
  obtain ⟨shr,s0,H0,Q0,S0,G0,og,hw,_,_,_,gc,xc,small,gs,xs,cap⟩ := Fcopy
  obtain ⟨τ,ts,r,p,h,α,lam,LA,ap,am,la0,lai,laL,lamP,lamL,dp,de,_,a,a0,aL,err,L,x,L0,qL,xL,mass,xW,xA⟩ :=
    physical_triangle_owner_compact_packet W W0 hw WL o A Z good og ag s K H Q S G s0 H0 Q0 S0 G0
      ω v (fun i=>v (A i)) l lp lm lz aff (fun i=>vL _ (ag i)) wl vL shr gc xc small gs xs cap
  let TL := fun (X : Nat→R) (a : R) (h : RealConverges X a)=>limit_along_strict_steps X a h τ ts
  let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
  let P := fun t=>orthogonalResidual (fun j=>W (τ t) (p j)) (h (τ t)) (U t)
  let q := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
  let z := fun t i=>inv (τ t) (B i)
  have zp t i : 0<z t i := compact_weight_positive _ _
  have zL i : RealConverges (fun t=>z t i) 0 := by simpa only [bz] using TL _ _ (wl _ (bg i))
  have vBL i j : RealConverges (fun t=>z t i*Z (τ t) (B i) j) (v (B i) j) := TL _ _ (vL _ (bg i) j)
  have Bpol i : dot (v (B i)) x≤0 := by
    rw [dot_comm]
    exact compact_polar_from_relative_scores U P (fun t=>Z (τ t) (B i)) q (fun t=>z t i) a K L 0 x (v (B i))
      qL (zL i) (by grind only) (fun _=>le_of_lt (compact_weight_positive _ _)) (fun t=>le_of_lt (zp t i))
      aL xL (vBL i) (fun t=>(err t _ (bg i) (ba i)).1) (fun t=>(err t _ (bg i) (ba i)).2)
  have Bf i j : dot (v (B i)) (f j)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z (τ t) (B i)) (fun t=>Z (τ t) (F j))
      (fun t=>z t i) (v (B i)) (f j) K (fun t=>le_of_lt (zp t i)) (zL i) (vBL i) (fun j'=>TL _ _ (fL j j'))
      (fun t=>cap _ _ _ (bg i) (fg j) (Ne.symm (fb j i)))
  have fn j i : dot (W0 i) (f j)=0 := geometry.2.2 _ (fg j) _ (fL j) i
  have vn D (dg : good D) i : dot (W0 i) (v D)=0 :=
    geometry.2.1 D dg _ (fun t=>inv t D) (fun t=>le_of_lt (compact_weight_positive _ _))
      (fun t=>compact_weight_profile_mass _ _) (vL D dg) i
  have Af j i : dot (v (A i)) (f j)=0 := by
    apply positive_dependency_polar_is_orthogonal (fun l=>v (A l)) l lp lz (f j)
    intro i
    have H := wl _ (ag i)
    have az : ω (A i)=0 := by
      exact azInput i
    rw [az] at H
    exact projected_polar_from_diverging_anchor (fun t=>Z t (A i)) (fun t=>Z t (F j))
      (fun t=>inv t (A i)) _ _ K (fun t=>le_of_lt (compact_weight_positive _ _)) H
      (vL _ (ag i)) (fL j) (fun t=>cap _ _ _ (ag i) (fg j) (Ne.symm (fa j i)))
  let E := fun i : Fin 2=>v (A i.succ)
  let Head := joinVectors W0 E
  have HI : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ geometry.1 tind
    (fun i j=>vn _ (ag j.succ) i)
  have gen i (u : Fin (n+4)→R) (hW : ∀ j,dot (W0 j) u=0) (hE : ∀ j,dot (E j) u=0) :
      dot (Head i) u=0 := by
    refine Fin.addCases (motive:=fun i=>dot (Head i) u=0) ?_ ?_ i
    · intro i;simpa only [Head,joinVectors,Fin.addCases_left] using hW i
    · intro i;simpa only [Head,joinVectors,Fin.addCases_right] using hE i
  have rel D (dg : good D) (dA : ∀ i,D≠A i) :
      RelativeScoreTail (fun t=>dot (U t) (Z (τ t) D)) (fun t=>dot (P t) (Z (τ t) D)) K :=
    ⟨fun t=>(err t D dg dA).1,a,fun _=>0,a0,fun _=>AwgnFieldToolkit.le_refl,aL,limit_const 0,
      fun t=>by rw [AwgnFieldToolkit.add_zero];exact (err t D dg dA).2⟩
  have Q := single_macro_spanning_regular_dispatch (h:=n+2) (d:=2)
    Head HI (fun i=>v (B i)) BI (fun i j=>gen i _ (vn _ (bg j)) (fun l=>ab l.succ j)) off U P
    (fun t i=>Z (τ t) (F i)) L K q x f L0 (fun _=>le_of_lt (compact_weight_positive _ _)) qL xL
    (fun i j=>TL _ _ (fL i j)) (fun i=>gen i _ xW xA) (fun j i=>gen i _ (fn j) (fun l=>Af j l.succ))
    mass Bpol Bf (fun i=>rel _ (fg i) (fa i))
  refine ⟨τ,ts,α,ap,am,?_⟩
  rcases Q with bd|⟨Lz,xP,c,c0,xe,sep,recv⟩
  · exact Or.inl bd
  · exact Or.inr ⟨r,p,(fun t=>h (τ t)),lam,LA,x,c,la0,lai,laL,lamP,lamL,dp,de,xW,by simpa only [Lz] using qL,
      xL,xP,c0,xe,sep,recv,fun i=>rel _ (bg i) (ba i)⟩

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
