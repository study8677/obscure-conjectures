import AWGNTriangleRegularFullRoute
import AWGNPairRegularLastLabelOrder

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 11000000 in
theorem triangle_regular_proper_activation {m n r k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WI : CoordinateIndependent W0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (p : Fin r→Fin n) (hp : ∀ t,CoordinateIndependent (fun j=>W t (p j)))
    (A : Fin 3→CentroidBlock m) (B : Fin 2→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i))
    (dist : Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) A B))
    (F : Fin (k+1)→CentroidBlock m) (f : Fin (k+1)→Fin (n+4)→R) (fg : ∀ i,good (F i))
    (fd : ∀ i j,F i≠Fin.addCases A B j) (cover : ∀ i,(∀ j,o i≠Fin.addCases A B j)→∃ j,o i=F j)
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (fW : ∀ i j,dot (W0 i) (f j)=0)
    (α lam : Nat→Fin 3→R) (den LA : Nat→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (LA0 : ∀ t,0≤LA t) (major : ∀ t i,centroidRawProfile (Z t (A i))≤LA t*α t i)
    (shr : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i)))) 0)
    (dp : ∀ t,0<den t)
    (v : CentroidBlock m→Fin (n+4)→R) (x : Fin (n+4)→R) (l : Fin 3→R)
    (lp : ∀ i,0<l i) (ll : ∀ i,RealConverges (fun t=>lam t i) (l i))
    (lamP : ∀ t i,0<lam t i) (lm : finSum l=1)
    (lz : coordinates (fun i=>v (A i)) l=(fun _=>0))
    (xp : 0<dot x x) (xn : ∀ i,dot (W0 i) x=0) (c : Fin 2→R) (c0 : ∀ i,0≤c i) (cz : ∃ i,c i=0)
    (anti : x=(fun j=> -(coordinates (fun i=>v (B i)) c j))) :
    let E := fun i : Fin 2=>v (A i.succ)
    let V := fun i=>v (B i)
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let P := fun t=>orthogonalResidual (fun j=>W t (p j)) (hp t) (U t)
    let q := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
    CoordinateIndependent E → CoordinateIndependent V →
    (∀ i j,dot (W0 i) (E j)=0) → (∀ i j,dot (W0 i) (V j)=0) →
    (∀ i j,dot (E i) (V j)=0) → (∀ i j,dot (E i) (f j)=0) →
    (∀ i j,c i=0→0<c j→dot (V i) (V j)=0) → (∀ i,0<c i→∀ j,dot (V i) (f j)=0) →
    (∀ t i,α t i=lam t i*inv t (A i)/den t) →
    (∀ i j,RealConverges (fun t=>inv t (A i)*Z t (A i) j) (v (A i) j)) →
    (∀ i j,RealConverges (fun t=>inv t (B i)*Z t (B i) j) (v (B i) j)) →
    (∀ i,RealConverges (fun t=>inv t (B i)) 0) →
    RealConverges q 0 →
    (∀ j,RealConverges (fun t=>q t*P t j) (x j)) →
    (∀ i,RelativeScoreTail (fun t=>dot (U t) (Z t (B i))) (fun t=>dot (P t) (Z t (B i))) K) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ θ : Nat→Fin 5→R,
      (∀ t i,0≤θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      HasTargetDotEdges (k+2) (fun t=>Fin.cases
        (coordinates (fun i=>Z (σ t) (Fin.addCases A B i)) (θ t)) (fun i=>Z (σ t) (F i))) := by
  intro E V inv U P q EI VI EW VW EV fE sep recv de Araw Braw BL qL pL rel
  obtain ⟨_,_,i,j,ne,ip,jz,ij,cone⟩ :=
    regular_nonzero_two_point_proper_support (r:=1) (b:=2) rfl (by decide) V x c c0 cz xp anti
  obtain ⟨σ,ss,g,D,gp,gap,sw,sR,DL,Droom,qX,deficit,edges,coarse⟩ :=
    triangle_regular_historical_packet W W0 WL Z o good s K H Q S G frame p hp A B ag bg
      α lam den LA ap am LA0 major shr dp v x l lp ll lamP lm lz xp xn de Araw Braw BL qL pL rel
  let ST := fun (Y : Nat→R) (a : R) (h : RealConverges Y a)=>limit_along_strict_steps Y a h σ ss
  let FR := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G σ ss frame
  let u := V i
  let vLast := V j
  let Head := joinVectors E (fun _ : Fin 1=>u)
  have SI (l : Fin 2) : CoordinateIndependent (fun _ : Fin 1=>V l) := by
    apply independent_injective_owner_subframe V VI (fun _ : Fin 1=>l)
    exact fun _ _ _=>Subsingleton.elim _ _
  have HI : CoordinateIndependent Head :=
    AwgnFieldProjection.independent_orthogonal_join _ _ EI (SI i) (fun l _=>EV l i)
  have HW l m : dot (W0 l) (Head m)=0 :=
    Fin.addCases (motive:=fun m=>dot (W0 l) (Head m)=0)
      (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using EW l a)
      (fun a=>by simpa only [Head,joinVectors,Fin.addCases_right] using VW l i) m
  have HO m : dot (Head m) vLast=0 :=
    Fin.addCases (motive:=fun m=>dot (Head m) vLast=0)
      (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using EV a j)
      (fun a=>by simpa only [Head,joinVectors,Fin.addCases_right,dot_comm u vLast] using sep j i jz ip) m
  have HF m k : dot (Head m) (f k)=0 :=
    Fin.addCases (motive:=fun m=>dot (Head m) (f k)=0)
      (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using fE a k)
      (fun a=>by simpa only [Head,joinVectors,Fin.addCases_right] using recv i ip k) m
  let src : Fin 5→CentroidBlock m := fun a=>Fin.addCases (motive:=fun _=>CentroidBlock m) A B a
  let L := appendReservedOwner (appendReservedOwner (fun a : Fin 3=>Fin.castAdd 2 a) (Fin.natAdd 3 i)) (Fin.natAdd 3 j)
  let whole := appendReservedOwner (appendReservedOwner A (B i)) (B j)
  have srcE a : src (L a)=whole a := by
    refine Fin.addCases (motive:=fun a=>src (L a)=whole a) ?_ ?_ a
    · intro b
      simp only [L,whole,append_reserved_owner_left]
      refine Fin.addCases (motive:=fun b=>src (appendReservedOwner (fun a : Fin 3=>Fin.castAdd 2 a)
        (Fin.natAdd 3 i) b)=appendReservedOwner A (B i) b) ?_ ?_ b
      · intro a;simp only [src,append_reserved_owner_left,Fin.addCases_left]
      · intro a;simp only [src,append_reserved_owner_right,Fin.addCases_right]
    · intro a;simp only [L,whole,src,append_reserved_owner_right,Fin.addCases_right]
  have Li : Function.Injective L := by
    apply append_reserved_owner_injective
    · apply append_reserved_owner_injective
      · intro a b h;exact Fin.ext (congrArg (fun z : Fin 5=>z.val) h)
      · intro a h
        have e := congrArg Fin.val h
        change a.val=3+i.val at e
        have h := a.isLt
        omega
    · intro a
      refine Fin.addCases (motive:=fun a=>appendReservedOwner (fun a : Fin 3=>Fin.castAdd 2 a)
        (Fin.natAdd 3 i) a≠Fin.natAdd 3 j) ?_ ?_ a
      · intro b h
        rw [append_reserved_owner_left] at h
        have e := congrArg Fin.val h
        change b.val=3+j.val at e
        have hb := b.isLt
        omega
      · intro b h
        rw [append_reserved_owner_right] at h
        have e := congrArg Fin.val h
        change 3+i.val=3+j.val at e
        exact ne (Fin.ext (by omega))
  have Ls l : ∃ a,L a=l := by
    refine Fin.addCases (motive:=fun l=>∃ a,L a=l) ?_ ?_ l
    · intro a;exact ⟨Fin.castAdd 1 (Fin.castAdd 1 a),by simp only [L,append_reserved_owner_left]⟩
    · intro a
      rcases ij a with rfl|rfl
      · exact ⟨Fin.castAdd 1 (Fin.natAdd 3 (0:Fin 1)),by simp only [L,append_reserved_owner_left,append_reserved_owner_right]⟩
      · exact ⟨Fin.natAdd 4 (0:Fin 1),by simp only [L,append_reserved_owner_right]⟩
  have cv l (h : ∀ a,o l≠whole a) : ∃ k,o l=F k := by
    apply cover l
    intro a eq
    obtain ⟨b,hb⟩ := Ls a
    exact h b (eq.trans ((congrArg src hb.symm).trans (srcE b)))
  have ai k a : F k≠A a := by simpa only [Fin.addCases_left] using fd k (Fin.castAdd 2 a)
  have bi k a : F k≠B a := by simpa only [Fin.addCases_right] using fd k (Fin.natAdd 3 a)
  obtain ⟨τ,ts,weight,wp,wm,target⟩ := regular_partial_with_one_reserve_closed
    (h:=2) rfl (0:Fin 3) (fun t=>W (σ t)) W0 WI (fun i j=>ST _ _ (WL i j)) E u vLast HI HW
    (fun a=>VW a j) HO (SI j) (fun t=>Z (σ t)) o good A (B i) (B j) ag (bg i) (bg j)
    (fun a b h=>Li (dist ((srcE a).trans (h.trans (srcE b).symm))))
    F f fg ai (fun a=>bi a i) (fun a=>bi a j) cv (fun a b=>ST _ _ (fl a b)) fW HF
    (fun t=>s (σ t)) g (fun t=>q (σ t)) g (fun _=>1) K H Q S G K0 FR (fun t=>sp _)
    gp gp (fun _=>compact_weight_positive _ _) (fun _=>by grind only)
    (fun _=>by simp only [Lean.Grind.Semiring.mul_one]) (ST _ _ sL) (ST _ _ qL) sw
    (by simpa only [Lean.Grind.Semiring.mul_one] using ST _ _ sL) gap (fun t=>α (σ t)) D
    (fun t=>ap _) (fun t=>am _) Droom x (c i) (-(dot x u)) (-(dot x vLast)) ip cone DL
    (fun a=>ST _ _ (Braw i a)) (fun a=>ST _ _ (Braw j a)) (ST _ _ (BL i)) (ST _ _ (BL j))
    qX (deficit i) (deficit j) sR (fun i j _=>Or.inl (edges i j))
    (fun i=>Or.inl ⟨(fun t=>LA (σ t)),(fun t=>LA0 _),
      (fun t=>by simpa only [Lean.Grind.Semiring.one_mul] using major (σ t) i),coarse⟩)
  let θ := fun t=>extendRegularWeight L (weight t)
  have θ0 t i : 0≤θ t i := by
    obtain ⟨j,rfl⟩ := Ls i
    dsimp only [θ]
    rw [extend_regular_weight_at_active _ Li]
    exact wp t j
  have θ1 t : finSum (θ t)=1 := by
    have He := extend_regular_weight_coordinates (d:=1) L (weight t) (fun _ _=>1)
    have V := congrFun He 0
    have Q : finSum (θ t)=finSum (weight t) := by simpa only [θ,coordinates,Lean.Grind.Semiring.mul_one] using V
    exact Q.trans (wm t)
  refine ⟨(fun t=>σ (τ t)),strict_steps_compose_sequences σ τ ss ts,θ,θ0,θ1,?_⟩
  have Eq t : coordinates (fun i=>Z (σ (τ t)) (src i)) (θ t)=
      coordinates (fun i=>Z (σ (τ t)) (whole i)) (weight t) := by
    simpa only [srcE] using extend_regular_weight_coordinates L (weight t) (fun i=>Z (σ (τ t)) (src i))
  change HasTargetDotEdges (k+2) (fun t=>Fin.cases (coordinates (fun i=>Z (σ (τ t)) (src i)) (θ t))
    (fun i=>Z (σ (τ t)) (F i)))
  simpa only [Eq] using target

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
