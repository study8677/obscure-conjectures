import AWGNThreeSimplexesRepeatedHeadLastGuard
import AWGNThreeSimplexesRetainedLastCallback
import AWGNFullSpanWithOneGuardRay

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def ActivatedSimplexGuards.withExactScheduleSix {m n d a e : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m}
    {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G} {A : Fin a→CentroidBlock m} {E : Fin e→Fin d→R}
    (act : ActivatedSimplexGuards W Z o good s K H Q S G fr A E) (σ : Nat→Nat) (eq : ∀ t,act.σ t=σ t) :
    ActivatedSimplexGuards W Z o good s K H Q S G fr A E where
  σ := σ
  ss := fun t=>by simpa only [←eq] using act.ss t
  θ := act.θ
  tp := act.tp
  tm := act.tm
  rate := fun i j=>by simpa only [←eq] using act.rate i j
  probe := fun t i=>Eq.mp (congrArg (fun l=>dot (E i) (orthogonalResidual (W l)
    (fr.2.2.2.2.2.2.2.1 l) (coordinates (fun j=>Z l (A j)) (act.θ t)))=0) (eq t)) (act.probe t i)
  g := act.g
  gp := act.gp
  small := fun j=>by simpa only [←eq] using act.small j
  sr := fun j=>by simpa only [←eq] using act.sr j
  hist := fun i j ne=>by simpa only [←eq] using act.hist i j ne
  Cal := act.Cal
  cL := fun i j=>Eq.mp (congrArg (fun seq : Nat→Nat=>RealConverges (fun t=>coordinates
    (fun k=>orthogonalResidual (W (seq t)) (fr.2.2.2.2.2.2.2.1 (seq t)) (Z (seq t) (A k))) (act.Cal t i) j)
    (E i j)) (funext eq)) (act.cL i j)
  cRoom := act.cRoom

set_option maxHeartbeats 20000000 in
theorem three_simplexes_second_singleton_on_head_closed_six {m n a f : Nat} (b : Fin 2→Nat)
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (B : (i : Fin 2)→Fin (b i+1)→CentroidBlock m) (bg : ∀ i j,good (B i j))
    (bi : ∀ i,Function.Injective (B i))
    (ba : ∀ i j l,B i j≠A l) (bb : ∀ i j,i≠j→∀ u w,B i u≠B j w)
    (Gd : CentroidBlock m) (gg : good Gd) (ga : ∀ i,Gd≠A i) (gb : ∀ i j,Gd≠B i j)
    (v : CentroidBlock m→Fin (n+6)→R) (ω : CentroidBlock m→R)
    (gz : ω Gd=0) (bz : ∀ i j,ω (B i j)=0)
    (az : ∀ j,ω (A j)=0)
    (lA : Fin (a+1)→R) (lAp : ∀ j,0<lA j) (lAz : coordinates (fun j=>v (A j)) lA=(fun _=>0))
    (Gpos : 0<dot (v Gd) (v Gd))
    (ti : CoordinateIndependent (fun j : Fin a=>v (A j.succ)))
    (tg : ∀ j : Fin a,dot (v (A j.succ)) (v Gd)=0)
    (p : SimplexCompactCovering W W0 Z o good A s K S v id)
    (pz : p.weight=0)
    (c_initial : R) (cp : 0<c_initial) (cx : p.val=(fun j=> -(c_initial*v Gd j)))
    (pb : ∀ i,SimplexCompactCovering W W0 Z o good (B i) s K S v id)
    (l : (i : Fin 2)→Fin (b i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (B i j)) (l i)=(fun _=>0))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j k,F i≠B j k) (fd : ∀ i,F i≠Gd)
    (y : Fin f→Fin (n+6)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (Hd : Fin (n+4)→Fin (n+6)→R) (HdI : CoordinateIndependent Hd)
    (D : Fin 2→CentroidBlock m) (dg : ∀ j,good (D j)) (dz : ∀ j,ω (D j)=0)
    (da : ∀ j i,D j≠A i) (dd : ∀ j,D j≠Gd) (db : ∀ r i j,D r≠B i j) (df : ∀ r i,D r≠F i)
    (bti : ∀ i,CoordinateIndependent (fun j : Fin (b i)=>v (B i j.succ)))
    (be : ∀ i (j : Fin (b i)) r,dot (v (B i j.succ)) (v (D r))=0)
    (bready : ∀ i,(pb i).weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o good (B i)
      s K H Q S G fr v (pb i)))
    (tD : ∀ (i : Fin a) j,dot (v (A i.succ)) (v (D j))=0)
    (gD : ∀ j,dot (v Gd) (v (D j))=0)
    (DI : CoordinateIndependent (fun j=>v (D j))) (di : Function.Injective D) (HDo : ∀ i j,dot (Hd i) (v (D j))=0)
    (off : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0)
    (xbH : ∀ i j,dot (Hd i) (pb j).val=0) (yH : ∀ i j,dot (Hd i) (y j)=0)
    (xbD : ∀ i j,dot (v (D i)) (pb j).val≤0) (yD : ∀ i j,dot (v (D i)) (y j)≤0)
    (u : Fin 2) (w : Fin 2) (uw : u≠w) (sepDW : dot (v (D u)) (v (D w))=0)
    (xbU : ∀ j,dot (v (D u)) (pb j).val=0) (yU : ∀ j,dot (v (D u)) (y j)=0)
    (normD : ∀ j,0<dot (v (D j)) (v (D j)))
    (normal : ∀ x : Fin (n+6)→R,(∀ i,dot (W0 i) x=0)→(∀ j : Fin a,dot (v (A j.succ)) x=0)→
      dot (v Gd) x=0→(∀ i j,dot (v (B i j)) x=0)→∀ i,dot (Hd i) x=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let C := appendReservedOwner A Gd
    let ref := joinVectors (fun i : Fin a=>v (A i.succ)) (fun _ : Fin 1=>v Gd)
    ∀ (act : ActivatedSimplexGuards W Z o good s K H Q S G fr C ref) (σ : Nat→Nat) (_ss : StrictSteps σ),
    let τ := fun t=>act.σ (σ t)
    ∀ (head : PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S
      C (fun t=>act.θ (σ t))) (c : R),0<c →
    let U := fun t=>coordinates (fun i=>Z (τ t) (C i)) (act.θ (σ t))
    let P := fun t=>orthogonalResidual (fun i=>W (τ t) (head.p i)) (head.hp t) (U t)
    let q := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
    RealConverges q 0 →
    (∀ j,RealConverges (fun t=>q t*P t j) (-(c*v (D u) j))) →
    (∀ j,RealConverges (fun t=>q t*orthogonalResidual (W (τ t)) (fr.2.2.2.2.2.2.2.1 (τ t)) (U t) j) (-(c*v (D u) j))) →
    Nonempty (ThreeGroupTargetWitness good Z F) := by
  classical
  intro inv iw iv C ref act σ ss τ head c cp2 U P q qL own glob
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have norm E (eg : good E) i : dot (W0 i) (v E)=0 := geom.2.1 _ eg _ _ (fun t=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (iv E eg) i
  have ri : CoordinateIndependent ref :=
    AwgnFieldProjection.independent_orthogonal_join _ _ ti (one_row_independent_of_positive _ Gpos) (fun j _=>tg j)
  have rw i j : dot (W0 i) (ref j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (ref j)=0)
    (fun j=>by simpa only [ref,joinVectors,Fin.addCases_left] using norm _ (ag j.succ) i)
    (fun j=>by simpa only [ref,joinVectors,Fin.addCases_right] using norm _ gg i) j
  have cg i : good (C i) := Fin.addCases (motive:=fun i=>good (C i))
    (fun j=>by simpa only [C,append_reserved_owner_left] using ag j)
    (fun _=>by simpa only [C,append_reserved_owner_right] using gg) i
  have ci : Function.Injective C := append_reserved_owner_injective _ _ ai (fun j=>Ne.symm (ga j))
  have disC Y (a : ∀ i,Y≠A i) (g : Y≠Gd) i : Y≠C i := Fin.addCases (motive:=fun i=>Y≠C i)
    (fun i=>by simpa only [C,append_reserved_owner_left] using a i)
    (fun _=>by simpa only [C,append_reserved_owner_right] using g) i
  have induced := head.external_relative (D u) (dg u) (disC _ (da u) (dd u))
  obtain ⟨J,retuned,acteq⟩ := activated_head_absorbs_next_single_guard_six W W0 WL Z o good s K H Q S G K0 sp fr
    C cg ci ref ri rw act σ ss q (fun _=>compact_weight_positive _ _) v ω (D u) (dg u)
    (disC _ (da u) (dd u)) (dz u) (normD u)
    (fun i=>Fin.addCases (motive:=fun i=>dot (ref i) (v (D u))=0)
      (fun i=>by simpa only [ref,joinVectors,Fin.addCases_left] using tD i u)
      (fun _=>by simpa only [ref,joinVectors,Fin.addCases_right] using gD u) i)
    c cp2 glob P own qL induced iw iv
  let act2 := retuned.withExactScheduleSix (fun t=>τ (t+J)) acteq
  let N := appendReservedOwner C (D u)
  let E := joinVectors ref (fun _ : Fin 1=>v (D u))
  let HH := joinVectors Hd (fun _ : Fin 1=>v (D u))
  let DS : Fin 2→CentroidBlock m := Fin.cases Gd (fun _=>D u)
  have nu i : good (N i) := Fin.addCases (motive:=fun i=>good (N i))
    (fun i=>by simpa only [N,append_reserved_owner_left] using cg i)
    (fun _=>by simpa only [N,append_reserved_owner_right] using dg u) i
  have ni : Function.Injective N := append_reserved_owner_injective _ _ ci (fun i=>Ne.symm (disC _ (da u) (dd u) i))
  have rdu i : dot (ref i) (v (D u))=0 := Fin.addCases (motive:=fun i=>dot (ref i) (v (D u))=0)
    (fun i=>by simpa only [ref,joinVectors,Fin.addCases_left] using tD i u)
    (fun _=>by simpa only [ref,joinVectors,Fin.addCases_right] using gD u) i
  have rDw i : dot (ref i) (v (D w))=0 := Fin.addCases (motive:=fun i=>dot (ref i) (v (D w))=0)
    (fun i=>by simpa only [ref,joinVectors,Fin.addCases_left] using tD i w)
    (fun _=>by simpa only [ref,joinVectors,Fin.addCases_right] using gD w) i
  have ei : CoordinateIndependent E := AwgnFieldProjection.independent_orthogonal_join _ _ ri
    (one_row_independent_of_positive _ (normD u)) (fun i _=>rdu i)
  have ew i j : dot (W0 i) (E j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (E j)=0)
    (fun j=>by simpa only [E,joinVectors,Fin.addCases_left] using rw i j)
    (fun _=>by simpa only [E,joinVectors,Fin.addCases_right] using norm _ (dg u) i) j
  have ed j : dot (E j) (v (D w))=0 := Fin.addCases (motive:=fun j=>dot (E j) (v (D w))=0)
    (fun j=>by simpa only [E,joinVectors,Fin.addCases_left] using rDw j)
    (fun _=>by simpa only [E,joinVectors,Fin.addCases_right] using sepDW) j
  have hi : CoordinateIndependent HH := AwgnFieldProjection.independent_orthogonal_join _ _ HdI
    (one_row_independent_of_positive _ (normD u)) (fun i _=>HDo i u)
  have kill (x : Fin (n+6)→R) (h : ∀ i,dot (Hd i) x=0) (d : dot (v (D u)) x=0) (i : Fin (n+5)) :
      dot (HH i) x=0 := Fin.addCases (motive:=fun i=>dot (HH i) x=0)
    (fun i=>by simpa only [HH,joinVectors,Fin.addCases_left] using h i)
    (fun _=>by simpa only [HH,joinVectors,Fin.addCases_right] using d) i
  have Hnormal (x : Fin (n+6)→R) (ww : ∀ i,dot (W0 i) x=0) (xp : ∀ i,dot (E i) x=0)
      (xb : ∀ i j,dot (v (B i j)) x=0) : ∀ i,dot (HH i) x=0 := kill x
    (normal x ww
      (fun j=>by simpa only [E,ref,joinVectors,Fin.addCases_left] using xp (Fin.castAdd 1 (Fin.castAdd 1 j)))
      (by simpa only [E,ref,joinVectors,Fin.addCases_left,Fin.addCases_right] using xp (Fin.castAdd 1 (Fin.natAdd a (0:Fin 1)))) xb)
    (by simpa only [E,joinVectors,Fin.addCases_right] using xp (Fin.natAdd (a+1) (0:Fin 1)))
  have spAll (x : Fin (n+6)→R) (xw : ∀ i,dot (W0 i) x=0) (xa : ∀ j,dot (v (A j)) x=0)
      (xb : ∀ i j,dot (v (B i j)) x=0) (xd : dot (v (D w)) x=0)
      (xs : ∀ i,dot (v (DS i)) x=0) : x=(fun _=>0) := by
    apply full_normal_guard_orthogonal_zero Hd HdI _ DI HDo off x (normal x xw (fun i=>xa i.succ) (xs 0) xb)
    intro j
    rcases two_polar_label_covers u j with eq|eq
    · subst j; exact xs 1
    · have ee : other_polar_label u=w := by
        rcases two_polar_label_covers u w with bad|good
        · exact (uw bad.symm).elim
        · exact good.symm
      rw [eq,ee];exact xd
  have disN Y (ac : ∀ i,Y≠C i) (ad : Y≠D u) i : Y≠N i :=
    Fin.addCases (motive:=fun i=>Y≠N i)
      (fun i=>by simpa only [N,append_reserved_owner_left] using ac i)
      (fun _=>by simpa only [N,append_reserved_owner_right] using ad) i
  have bc i j : ∀ l,B i j≠N l := disN _ (disC _ (ba i j) (Ne.symm (gb i j))) (Ne.symm (db u i j))
  have fc i : ∀ j,F i≠N j := disN _ (disC _ (fa i) (fd i)) (Ne.symm (df u i))
  have dw : ∀ j,D w≠N j := disN _ (disC _ (da w) (dd w)) (fun eq=>uw (di eq).symm)
  let hist0 := HistoricalGuardSponsor.ofCover p ag sp (v Gd) c_initial cp pz cx
  let hist1 : HistoricalGuardSponsor (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S (v (D u)) :=
    ⟨a+2,C,cg,(fun t=>act.θ (σ t)),(fun t j=>le_of_lt (act.tp _ _)),(fun t=>act.tm _),head,q,
      (fun _=>le_of_lt (compact_weight_positive _ _)),qL,c,cp2,own⟩
  apply three_simplexes_repeated_head_last_guard_six b W W0 WL Z o good s K H Q S G sp fr
    N nu ni E ei ew act2 B bg bc bb v ω bz pb l lp lz F fg fi fc fb y yL HH hi
    (D w) (dg w) (dz w) dw (db w) (df w) (normD w) ed (fun i=>kill _ (fun j=>HDo j w) sepDW i)
    (fun i j=>kill _ (fun k=>xbH k j) (xbU j) i) (fun i j=>kill _ (fun k=>yH k j) (yU j) i)
    (xbD w) (yD w) _ Hnormal iw iv
  intro ρ rs _stage second hI sel c3 cp3 sz rz aZ bZ fZ
  let χ := fun t=>act2.σ (ρ t)
  have cs : StrictSteps χ := strict_steps_compose_sequences act2.σ ρ act2.ss rs
  let Lχ := fun (a : Nat→R) (c : R) (l : RealConverges a c)=>limit_along_strict_steps a c l χ cs
  have os : StrictSteps (fun t=>ρ t+J) := fun t=>Nat.add_lt_add_right (rs t) J
  let HS : ∀ i,HistoricalGuardSponsor (fun t=>W (χ t)) (fun t=>Z (χ t)) o good (fun t=>s (χ t)) K S (v (DS i)) :=
    Fin.cases (motive:=fun i=>HistoricalGuardSponsor (fun t=>W (χ t)) (fun t=>Z (χ t)) o good (fun t=>s (χ t)) K S (v (DS i)))
      (hist0.along χ cs)
      (fun _=>hist1.along (fun t=>ρ t+J) os)
  let frχ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G χ cs fr
  obtain ⟨br⟩ := bready sel sz
  obtain ⟨R'⟩ := three_simplexes_retained_last_callback_six b (fun t=>W (χ t)) W0
    (fun i j=>Lχ _ _ (WL i j)) (fun t=>Z (χ t)) o good (fun t=>s (χ t)) K H Q S G K0
    (fun t=>sp (χ t)) frχ N nu ni (fun t=>act2.θ (ρ t)) (fun t j=>act2.tp _ _) (fun t=>act2.tm _)
    (fun i j=>limit_along_strict_steps _ _ (act2.rate i j) ρ rs) second hI aZ
    B bg bi bc bb v ω bz (fun i=>(pb i).rebase χ cs) l lp lz F fg fi fc fb fZ (D w) (dg w) (dz w)
    dw (db w) (df w) (normD w) sel (bti sel) (fun j=>be sel j w) sz (br.along χ cs) c3 cp3 rz bZ
    A ag az (fun i=>Ne.symm (da w i)) (fun i j=>Ne.symm (ba sel j i)) lA lAp lAz
    DS (fun i=>Fin.cases (motive:=fun i=>good (DS i)) gg (fun _=>dg u) i)
    (fun i=>Fin.cases (motive:=fun i=>ω (DS i)=0) gz (fun _=>dz u) i)
    (fun i=>Fin.cases (motive:=fun i=>DS i≠D w) (Ne.symm (dd w)) (fun _ eq=>uw (di eq)) i)
    (fun i=>Fin.cases (motive:=fun i=>∀ j,DS i≠B sel j) (gb sel) (fun _=>db u sel) i)
    HS
    (fun i=>Fin.cases (motive:=fun i=>∀ j,(HS i).atoms j≠D w) (fun j=>Ne.symm (da w j)) (fun _ j=>Ne.symm (disC _ (da w) (dd w) j)) i)
    (fun i=>Fin.cases (motive:=fun i=>∀ j k,(HS i).atoms j≠B sel k) (fun j k=>Ne.symm (ba sel k j))
      (fun _ j k=>Ne.symm (disC _ (ba sel k) (Ne.symm (gb sel k)) j)) i)
    spAll (fun D h=>Lχ _ _ (iw D h)) (fun D h j=>Lχ _ _ (iv D h j))
  exact ⟨⟨(fun t=>χ (R'.σ t)),strict_steps_compose_sequences χ R'.σ cs R'.ss,
    R'.arity,R'.A,R'.ag,R'.aa,R'.af,R'.α,R'.ap,R'.am,R'.edges⟩⟩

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
