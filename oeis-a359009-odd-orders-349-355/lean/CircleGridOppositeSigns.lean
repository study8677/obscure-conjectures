import CircleOppositeSideClosure
import OddDualAnchorGrid
import CompletionIVT
namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing AwgnCompletion IntCap A359Topology A359IVT
local notation "R" => RatCompletion

theorem circle_power_mix_grid (A : Carrier) (p q : Point R) (t : R) :
    A.power (mix p q t)=(1-t)*A.power p+t*A.power q-(t*(1-t))*(p.sub q).normSq := by
  simp only [Carrier.power,circlePower,mix,Point.add,Point.sub,scale,Point.normSq]
  grind only

theorem circle_radical_mix_grid (A B : Carrier) (p q : Point R) (t : R) :
    B.power (mix p q t)-A.power (mix p q t)=
      (1-t)*(B.power p-A.power p)+t*(B.power q-A.power q) := by
  rw [circle_power_mix_grid,circle_power_mix_grid]
  grind only

noncomputable def chordLineSide (a b x : Point R) : R := (b.sub a).cross (x.sub a)

theorem chordLineSide_mix (a b p q : Point R) (t : R) :
    chordLineSide a b (mix p q t)=(1-t)*chordLineSide a b p+t*chordLineSide a b q := by
  grind only [chordLineSide,mix,Point.add,Point.sub,Point.cross,scale]

theorem chordLineSide_mix_zero (a b : Point R) (t : R) :
    chordLineSide a b (mix a b t)=0 := by
  grind only [chordLineSide,mix,Point.add,Point.sub,Point.cross,scale]

theorem chordLineSide_cont (a b : Point R) : ScalarContinuous (chordLineSide a b) := by
  change ScalarContinuous (fun p => (b.sub a).x*(p.y-a.y)-(b.sub a).y*(p.x-a.x))
  have cx : ScalarContinuous (fun p=>p.x) := fun _ _ h=>h.1
  have cy : ScalarContinuous (fun p=>p.y) := fun _ _ h=>h.2
  have k (v : R) : ScalarContinuous (fun _=>v) := fun _ _ _=>limit_const v
  exact sc_sub (sc_mul (k _) (sc_sub cy (k _))) (sc_mul (k _) (sc_sub cx (k _)))

theorem chordLineSide_param {a b p : Point R} (ab : a≠b) (z : chordLineSide a b p=0) :
    ∃ t,p=mix a b t := by
  let v := b.sub a
  let w := p.sub a
  have zw : v.cross w=0 := z
  have ne := point_sub_ne_coord b a (Ne.symm ab)
  have span : ∃ t,w=scale t v := by
    by_cases hx : v.x≠0
    · let t := w.x/v.x
      have tx : t*v.x=w.x := AwgnFieldToolkit.div_mul_cancel hx
      have y' : v.x*(w.y-t*v.y)=0 := by grind only [Point.cross]
      have ty := zero_factor_right v.x (w.y-t*v.y) hx y'
      exact ⟨t,point_ext_rc _ _ (by grind only [scale]) (by grind only [scale])⟩
    · have hy : v.y≠0 := ne.resolve_left hx
      let t := w.y/v.y
      have ty : t*v.y=w.y := AwgnFieldToolkit.div_mul_cancel hy
      have x' : v.y*(w.x-t*v.x)=0 := by grind only [Point.cross]
      have tx := zero_factor_right v.y (w.x-t*v.x) hy x'
      exact ⟨t,point_ext_rc _ _ (by grind only [scale]) (by grind only [scale])⟩
  obtain ⟨t,ht⟩ := span
  have x := congrArg Point.x ht
  have y := congrArg Point.y ht
  refine ⟨t,point_ext_rc _ _ ?_ ?_⟩
  · dsimp only [w,v] at x
    grind only [mix,scale,Point.add,Point.sub]
  · dsimp only [w,v] at y
    grind only [mix,scale,Point.add,Point.sub]

theorem carrier_line_only_two (A : Carrier) (g h w : Point R) (gh : g≠h)
    (ag : A.has g) (ah : A.has h) (aw : A.has w) (lin : chordLineSide g h w=0) :
    w=g ∨ w=h := by
  obtain ⟨t,rfl⟩ := chordLineSide_param gh lin
  have power := circle_power_mix_grid A g h t
  change A.power g=0 at ag
  change A.power h=0 at ah
  change A.power (mix g h t)=0 at aw
  rw [ag,ah,aw] at power
  have norm := norm_positive_of_nonzero_coord _ (point_sub_ne_coord g h gh)
  have p0 : (g.sub h).normSq*(t*(1-t))=0 := by grind only
  have tz := zero_factor_right _ _ (by grind) p0
  by_cases h0 : t=0
  · exact Or.inl (h0 ▸ mix_zero g h)
  · have h1 : t=1 := by have h0' := zero_factor_right t (1-t) h0 tz; grind only
    exact Or.inr (h1 ▸ mix_one g h)

theorem radical_line_chord_grid (A B : Carrier) (p q w : Point R) (pq : p≠q)
    (AB : A≠B) (ap : A.has p) (bp : B.has p) (aq : A.has q) (bq : B.has q)
    (rw : B.power w=A.power w) :
    ∃ t,w=mix p q t := by
  have cent : A.center≠B.center := by
    intro c
    apply AB
    apply Carrier.ext_fields c
    change circlePower A.center A.rsq p=0 at ap
    change circlePower B.center B.rsq p=0 at bp
    rw [c] at ap
    grind only [circlePower]
  let v := B.center.sub A.center
  have nz : v.x≠0 ∨ v.y≠0 := point_sub_ne_coord B.center A.center (Ne.symm cent)
  have dq : v.dot (q.sub p)=0 := by
    unfold Carrier.has Carrier.power at ap bp aq bq
    dsimp only [v]
    grind only [circlePower,Point.normSq,Point.dot,Point.sub]
  have dw : v.dot (w.sub p)=0 := by
    unfold Carrier.has Carrier.power at ap bp
    unfold Carrier.power at rw
    dsimp only [v]
    grind only [circlePower,Point.normSq,Point.dot,Point.sub]
  obtain ⟨s,hs⟩ := perpendicular_spans v (q.sub p) nz dq
  obtain ⟨t,ht⟩ := perpendicular_spans v (w.sub p) nz dw
  have tr : chordLineSide p q w=0 := by
    unfold chordLineSide
    rw [←hs,←ht]
    grind only [Point.cross,scale]
  exact chordLineSide_param pq tr

theorem circle_mix_inside_parameter (A : Carrier) (p q : Point R) (t : R)
    (ap : A.has p) (aq : A.has q) (ins : A.power (mix p q t)<0) :
    0<t ∧ t<1 := by
  have eq := circle_power_mix_grid A p q t
  change A.power p=0 at ap
  change A.power q=0 at aq
  rw [ap,aq] at eq
  have nn (u : R) : 0≤u*u := zsq_nonneg u
  have N : 0≤(p.sub q).normSq := by
    unfold Point.normSq
    have x:=nn (p.sub q).x
    have y:=nn (p.sub q).y
    grind only
  constructor
  · by_cases pos : 0<t
    · exact pos
    · have a : 0≤(-t)*(1-t) := mul_nonneg (by grind) (by grind)
      have b := mul_nonneg a N
      grind only
  · by_cases lt : t<1
    · exact lt
    · have a : 0≤t*(t-1) := mul_nonneg (by grind) (by grind)
      have b := mul_nonneg a N
      grind only

theorem opposite_circle_sides_swap_to_line (A B : Carrier) (g h p q : Point R)
    (AB : A≠B) (pq : p≠q)
    (ag : A.has g) (ah : A.has h) (ap : A.has p) (bp : B.has p) (aq : A.has q) (bq : B.has q)
    (gap : B.power g<0) (hap : 0<B.power h) :
    (chordLineSide g h p<0 ∧ 0<chordLineSide g h q) ∨
      (0<chordLineSide g h p ∧ chordLineSide g h q<0) := by
  let F := fun x : R=>B.power (mix g h x)-A.power (mix g h x)
  have C : SeqContinuous F := by
    intro X x cv
    have cm : SeqConvergesPoint (fun j=>mix g h (X j)) (mix g h x) :=
      ⟨(mix_continuous g h).1 X x cv,(mix_continuous g h).2 X x cv⟩
    apply limit_sub
    · exact circlePower_cont B.center B.rsq _ _ cm
    · exact circlePower_cont A.center A.rsq _ _ cm
  have f0 : F 0<0 := by
    change A.power g=0 at ag
    dsimp only [F]
    rw [mix_zero,ag]
    grind only
  have f1 : 0<F 1 := by
    change A.power h=0 at ah
    dsimp only [F]
    rw [mix_one,ah]
    grind only
  obtain ⟨t,t0,t1,tz⟩ := ivt F 0 1 C (by grind) (by grind) (by grind)
  have t0' : 0<t := by
    by_cases e : t=0
    · rw [e] at tz; grind only
    · grind only
  have t1' : t<1 := by
    by_cases e : t=1
    · rw [e] at tz; grind only
    · grind only
  have gh : g≠h := fun eq=>by rw [eq] at gap; grind only
  have ins : A.power (mix g h t)<0 := by
    have k := circle_power_mix_grid A g h t
    change A.power g=0 at ag
    change A.power h=0 at ah
    rw [ag,ah] at k
    have n := norm_positive_of_nonzero_coord _ (point_sub_ne_coord g h gh)
    have u := AwgnFieldToolkit.mul_pos t0' (show 0<1-t by grind)
    have v := AwgnFieldToolkit.mul_pos u n
    grind only
  obtain ⟨s,se⟩ := radical_line_chord_grid A B p q (mix g h t) pq AB ap bp aq bq (by dsimp [F] at tz;grind only)
  rw [se] at ins
  obtain ⟨s0,s1⟩ := circle_mix_inside_parameter A p q s ap aq ins
  have line := chordLineSide_mix g h p q s
  rw [←se,chordLineSide_mix_zero] at line
  have pnz : chordLineSide g h p≠0 := by
    intro lin
    rcases carrier_line_only_two A g h p gh ag ah ap lin with e|e
    · rw [e] at bp
      unfold Carrier.has at bp
      grind only
    · rw [e] at bp
      unfold Carrier.has at bp
      grind only
  by_cases sign : chordLineSide g h p<0
  · left
    refine ⟨sign,?_⟩
    by_cases qc : 0<chordLineSide g h q
    · exact qc
    · have lo := mul_nonneg (show 0≤s by grind) (show 0≤ -(chordLineSide g h q) by grind)
      have hi := AwgnFieldToolkit.mul_pos (show 0<1-s by grind) (show 0< -(chordLineSide g h p) by grind)
      grind only
  · right
    refine ⟨by grind only,?_⟩
    by_cases qc : chordLineSide g h q<0
    · exact qc
    · have lo := mul_nonneg (show 0≤s by grind) (show 0≤chordLineSide g h q by grind)
      have hi := AwgnFieldToolkit.mul_pos (show 0<1-s by grind) (show 0<chordLineSide g h p by grind)
      grind only

theorem no_regular_edge_crossing_both_with_grid_blockers
    (L : List Carrier) (M : List (Point R)) (A B : Carrier) (AB : A≠B)
    (S : PlaneSet) (con : Connected S) (S_A : ∀ x,S x→A.has x) (S_reg : ∀ x,S x→regular L M x)
    (p q g h : Point R) (pq : p≠q) (ap : A.has p) (bp : B.has p) (aq : A.has q) (bq : B.has q)
    (pc : BoxClosure S p) (qc : BoxClosure S q)
    (ag : A.has g) (ah : A.has h) (gr : ¬regular L M g) (hr : ¬regular L M h)
    (gap : B.power g<0) (hap : 0<B.power h) : False := by
  have gh : g≠h := fun e=>by rw [e] at gap; grind only
  have z : ∃ w,S w ∧ chordLineSide g h w=0 := by
    rcases opposite_circle_sides_swap_to_line A B g h p q AB pq ag ah ap bp aq bq gap hap with a|a
    · exact scalar_opposite_signs_force_zero_connected_closure _ _ (chordLineSide_cont _ _) con _ _ pc qc a.1 a.2
    · exact scalar_opposite_signs_force_zero_connected_closure _ _ (chordLineSide_cont _ _) con _ _ qc pc a.2 a.1
  obtain ⟨w,wm,eq⟩ := z
  rcases carrier_line_only_two A g h w gh ag ah (S_A w wm) eq with rfl|rfl
  · exact gr (S_reg _ wm)
  · exact hr (S_reg _ wm)

#print axioms no_regular_edge_crossing_both_with_grid_blockers
end A359AllOrder
