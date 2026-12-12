import UnlabelledChords

namespace A401089.VertexRelabelling

open Lean.Grind Std ComplexPair SupportFourier SupportGeometry UnlabelledChords OrderedRing

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def indices : List Int := [0,1,2,3,4]

def vertices (w : Phase5 R) (c q : ComplexPair R) : List (ComplexPair R) :=
  indices.map (fun j => c+w.atIndex j*q)

def total (xs : List (ComplexPair R)) : ComplexPair R :=
  xs.foldr (·+·) 0

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_perm {xs ys : List (ComplexPair R)} (hp : xs.Perm ys) :
    total xs=total ys := by
  induction hp with
  | nil => rfl
  | cons a p ih =>
    change a+total _=a+total _
    rw [ih]
  | swap a b l =>
    change b+(a+total l)=a+(b+total l)
    grind
  | trans p q ih ih' => exact ih.trans ih'

theorem vertices_total (w : Phase5 R) (c q : ComplexPair R) :
    total (vertices w c q)=5*c := by
  have hh := fifth_sum_zero w
  unfold sum5 at hh
  change c+w.atIndex 0*q+(c+w.atIndex 1*q+(c+w.atIndex 2*q+
    (c+w.atIndex 3*q+(c+w.atIndex 4*q+0))))=5*c
  grind

theorem vertexlist_nodup (w : Phase5 R) (c q : ComplexPair R)
    (hq : q≠0) (hinj : ∀ i j : Int, i∈indices → j∈indices → w.atIndex i=w.atIndex j → i=j) :
    (vertices w c q).Nodup := by
  unfold vertices List.Nodup
  apply List.pairwise_map.mpr
  have hn : indices.Nodup := by decide
  apply List.Pairwise.imp_of_mem _ hn
  intro i j hi hj hne he
  have hzero : (w.atIndex i-w.atIndex j)*q=0 := by grind
  have heq := (no_zero_divisors _ _ hzero).resolve_right hq
  exact hne (hinj i j hi hj (by grind))

theorem center_of_same_vertex_set (w : Phase5 R) (c q d r : ComplexPair R)
    (hq : q≠0) (hr : r≠0)
    (hinj : ∀ i j : Int, i∈indices → j∈indices → w.atIndex i=w.atIndex j → i=j)
    (hset : ∀ x, x∈vertices w c q ↔ x∈vertices w d r) : c=d := by
  have hP := (List.perm_ext_iff_of_nodup
    (vertexlist_nodup w c q hq hinj) (vertexlist_nodup w d r hr hinj)).mpr hset
  have h := total_perm hP
  rw [vertices_total,vertices_total] at h
  have h5 : (5:ComplexPair R)≠0 := by
    intro heq
    have h' := congrArg ComplexPair.re heq
    change (5:R)=0 at h'
    grind
  have hz : (5:ComplexPair R)*(c-d)=0 := by grind
  have hd := (no_zero_divisors _ _ hz).resolve_left h5
  grind

theorem same_vertex_set_cyclic (w : Phase5 R) (c q d r : ComplexPair R)
    (hq : q≠0) (hr : r≠0)
    (hinj : ∀ i j : Int, i∈indices → j∈indices → w.atIndex i=w.atIndex j → i=j)
    (hset : ∀ x, x∈vertices w c q ↔ x∈vertices w d r) :
    c=d ∧ ∃ k : Int, k∈indices ∧ ∀ j : Int,
      d+w.atIndex j*r=c+w.atIndex (k+j)*q := by
  have hc := center_of_same_vertex_set w c q d r hq hr hinj hset
  have hrM : d+r∈vertices w d r := by
    unfold vertices
    refine List.mem_map.mpr ⟨0,by decide,?_⟩
    rw [w.zero,Semiring.one_mul]
  obtain ⟨k,hk,hv⟩ := List.mem_map.mp ((hset (d+r)).mpr hrM)
  have h : r=w.atIndex k*q := by grind
  refine ⟨hc,k,hk,fun j =>?_⟩
  rw [h,w.add]
  grind

theorem phase5_circle_injective (P : Int → R × R) (n : Int) (hn : 0<n)
    (h0 : P 0=(1,0)) (hN : P (10*n)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<10*n → 0<(P j).2) :
    let w := unitPhase5 P n hn h0 hN ha hu hs
    ∀ i j : Int, i∈indices → j∈indices → w.atIndex i=w.atIndex j → i=j := by
  dsimp only
  intro i j hi hj heq
  unfold indices at hi hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj
  have hi' : 0≤i ∧ i<5 := by omega
  have hj' : 0≤j ∧ j<5 := by omega
  have hz (i : Int) : (unitPhase5 P n hn h0 hN ha hu hs).atIndex i=circleZ P (2*n*i) := by
    change ofPair (P (4*n*i))=ofPair (P (2*n*i+2*n*i))
    rw [show 4*n*i=2*n*i+2*n*i by grind]
  rw [hz,hz] at heq
  have hh : P (5*n+5*n)=(-1,0) := by rwa [show 5*n+5*n=10*n by omega]
  obtain ⟨k,hk⟩ := (circleZ_eq_iff_div P (5*n) _ _ (by omega) h0 hh ha hu
    (fun j hj hJ => hs j hj (by omega))).mp heq
  have hk' : 2*n*i-2*n*j=2*(5*n)*k := hk
  have hmul : (2*n)*(i-j-5*k)=0 := by grind
  have hp : 2*n≠0 := by omega
  have he : i-j-5*k=0 := (Int.mul_eq_zero.mp hmul).resolve_left hp
  omega


theorem anchored_unique (P : Int → R × R) (n : Int) (hn : 0<n)
    (h0 : P 0=(1,0)) (hN : P (10*n)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<10*n → 0<(P j).2)
    (c q : ComplexPair R) (hq : q≠0)
    (s k t l : Int) (e f : Int → Int)
    (x : Anchored P n (unitPhase5 P n hn h0 hN ha hu hs) c q s k e)
    (y : Anchored P n (unitPhase5 P n hn h0 hN ha hu hs) c q t l f) :
    s=t ∧ k=l ∧ e=f := by
  let w := unitPhase5 P n hn h0 hN ha hu hs
  let z := circleZ P
  let v j := c+w.atIndex j*q
  obtain ⟨s0,sN,k0,k5,er,sp,se⟩ := x
  obtain ⟨t0,tN,l0,l5,fr,tp,te⟩ := y
  obtain ⟨nw,wpos,_,_,_⟩ := unitPhase5_props P n hn h0 hN ha hu hs
  have wz (j : Int) : w.atIndex j=z (2*n*j) := by
    change ofPair (P (4*n*j))=ofPair (P (2*n*j+2*n*j))
    rw [show 4*n*j=2*n*j+2*n*j by grind]
  have align (s : Int) (j : Int) : z (s+2*n*j)=w.atIndex j*z s := by
    unfold z
    rw [circleZ_add P ha,wz]
    unfold z
    rw [CommSemiring.mul_comm]
  have offset_side (s k : Int) (e : Int → Int) (j : Int)
      (a : onSegment (z (s+2*n*j-e j)) (z (s+2*n*j+e j)) (v (k+j-1)))
      (b : onSegment (z (s+2*n*j-e j)) (z (s+2*n*j+e j)) (v (k+j))) :
      dot (v (k+j-1)) (z (s+2*n*j))=(z (e j)).re ∧
      dot (v (k+j)) (z (s+2*n*j))=(z (e j)).re := by
    have h := chord_dot_values P h0 ha hu (s+2*n*j) (e j)
    exact ⟨segment_preserves_line _ _ _ _ _ h.1 h.2 a,
      segment_preserves_line _ _ _ _ _ h.1 h.2 b⟩
  have side1 := offset_side s k e 0 (se 0).1 (se 0).2
  have side2 := offset_side t l f (k-l) (te (k-l)).1 (te (k-l)).2
  simp only [Int.mul_zero,Int.add_zero] at side1
  rw [show l+(k-l)=k by omega] at side2
  let a := z s
  let b := z (t+2*n*(k-l))
  let q' := w.atIndex k*q
  let d := v k-v (k-1)
  have eq1 : dot d a=0 := by unfold d a; rw [dot_sub,side1.1,side1.2]; grind
  have eq2 : dot d b=0 := by unfold d b; rw [dot_sub,side2.1,side2.2]; grind
  have ap : 0<dot q' a := sp
  have bp : 0<dot q' b := by
    have e : q'=w.atIndex (k-l)*(w.atIndex l*q) := by
      unfold q'
      rw [show k=l+(k-l) by omega,w.add]
      grind
    unfold b
    rw [e,align,dot_rotate _ _ _ (nw (k-l))]
    exact tp
  have an : norm a=1 := hu (s+s)
  have bn : norm b=1 := hu ((t+2*n*(k-l))+(t+2*n*(k-l)))
  have dn : d≠0 := by
    intro eq
    have hh : w.atIndex k*q=w.atIndex (k-1)*q := by unfold d v at eq; grind
    have ee : w.atIndex k=w.atIndex (k-1) := by
      have h' : (w.atIndex k-w.atIndex (k-1))*q=0 := by grind
      have h'' := (no_zero_divisors _ _ h').resolve_right hq
      grind
    have ek : w.atIndex k=w.atIndex (k-1)*w.atIndex 1 := by
      rw [← w.add,show k-1+1=k by omega]
    have hz : w.atIndex (k-1)≠0 := by
      intro he
      have h' := nw (k-1)
      rw [he] at h'
      change (0:R)*0+0*0=1 at h'
      grind
    have hzero : w.atIndex (k-1)*(w.atIndex 1-1)=0 := by grind
    have h1 := (no_zero_divisors _ _ hzero).resolve_left hz
    exact w.nontrivial (by grind)
  have ab := positive_normal_unique d q' a b dn an bn eq1 eq2 ap bp
  have hm : P (5*n+5*n)=(-1,0) := by rwa [show 5*n+5*n=10*n by omega]
  obtain ⟨m,hmul⟩ := (circleZ_eq_iff_div P (5*n) _ _ (by omega) h0 hm ha hu
    (fun j hj hJ => hs j hj (by omega))).mp ab
  have E : s=t+2*n*(k-l+5*m) := by
    have Ee : s-(t+2*n*(k-l))=2*(5*n)*m := hmul
    grind
  have Est : s=t := by
    obtain ⟨r,_,_,_,hr⟩ := canonical_normal_residue s n hn
    have hsr : s=r := hr s s0 sN ⟨0,by grind⟩
    have htr : t=r := hr t t0 tN ⟨k-l+5*m,by omega⟩
    exact hsr.trans htr.symm
  have Ekl : k=l := by
    have h1 : 2*n*(k-l+5*m)=0 := by grind
    have h2 : k-l+5*m=0 := (Int.mul_eq_zero.mp h1).resolve_left (by omega)
    omega
  refine ⟨Est,Ekl,?_⟩
  subst t
  subst l
  funext j
  have a' := (offset_side s k e j (se j).1 (se j).2).2
  have b' := (offset_side s k f j (te j).1 (te j).2).2
  exact chord_offset_unique P (10*n) _ _ h0 hN ha hu hs (er j).1 (fr j).1
    (by have := (er j).2; omega) (by have := (fr j).2; omega) (a'.symm.trans b')


theorem same_offsets_same_geometry (P : Int → R × R) (n : Int) (hn : 0<n)
    (h0 : P 0=(1,0)) (hN : P (10*n)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<10*n → 0<(P j).2)
    (c q d r : ComplexPair R) (s k l : Int) (e : Int → Int)
    (x : Anchored P n (unitPhase5 P n hn h0 hN ha hu hs) c q s k e)
    (y : Anchored P n (unitPhase5 P n hn h0 hN ha hu hs) d r s l e) :
    let w := unitPhase5 P n hn h0 hN ha hu hs
    ∀ j : Int, c+w.atIndex (k+j)*q=d+w.atIndex (l+j)*r := by
  dsimp only
  intro j
  let w := unitPhase5 P n hn h0 hN ha hu hs
  let z := circleZ P
  let u (k : Int) := z (s+2*n*k)
  let v := c+w.atIndex (k+j)*q
  let v' := d+w.atIndex (l+j)*r
  have incid1 : dot v (u j)=dot v' (u j) := by
    have hh := chord_dot_values P h0 ha hu (s+2*n*j) (e j)
    exact (segment_preserves_line _ _ _ _ _ hh.1 hh.2 (x.2.2.2.2.2.2 j).2).trans
      (segment_preserves_line _ _ _ _ _ hh.1 hh.2 (y.2.2.2.2.2.2 j).2).symm
  have incid2 : dot v (u (j+1))=dot v' (u (j+1)) := by
    have hh := chord_dot_values P h0 ha hu (s+2*n*(j+1)) (e (j+1))
    have hL := segment_preserves_line _ _ _ _ _ hh.1 hh.2 (x.2.2.2.2.2.2 (j+1)).1
    have hR := segment_preserves_line _ _ _ _ _ hh.1 hh.2 (y.2.2.2.2.2.2 (j+1)).1
    rw [show k+(j+1)-1=k+j by omega] at hL
    rw [show l+(j+1)-1=l+j by omega] at hR
    exact hL.trans hR.symm
  have det_ne : det (u j) (u (j+1))≠0 := by
    have hh : u (j+1)=u j*w.atIndex 1 := by
      change circleZ P (s+2*n*(j+1))=circleZ P (s+2*n*j)*w.atIndex 1
      have he : w.atIndex 1=circleZ P (2*n) := by
        change ofPair (P (4*n*1))=ofPair (P (2*n+2*n))
        rw [show 4*n*1=2*n+2*n by omega]
      rw [he,← circleZ_add P ha,show s+2*n*(j+1)=s+2*n*j+2*n by grind]
    have hn' : norm (u j)=1 := hu ((s+2*n*j)+(s+2*n*j))
    rw [hh,det_next,hn']
    have hw := (unitPhase5_props P n hn h0 hN ha hu hs).2.1
    change 0<(w.atIndex 1).im at hw
    grind
  exact intersect_unique _ _ _ _ det_ne incid1 incid2


theorem indices_iff (i : Int) : i∈indices ↔ 0≤i ∧ i<5 := by
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false]
  omega

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem vertex_mem_iff (w : Phase5 R) (c q x : ComplexPair R) :
    x∈vertices w c q ↔ ∃ j : Int, c+w.atIndex j*q=x := by
  unfold vertices
  constructor
  · intro h
    obtain ⟨j,_,eq⟩ := List.mem_map.mp h
    exact ⟨j,eq⟩
  · rintro ⟨j,h⟩
    refine List.mem_map.mpr ⟨j%5,(indices_iff _).mpr ⟨by omega,by omega⟩,?_⟩
    rw [← phase5_reduce w j,h]

theorem anchored_same_set_iff (P : Int → R × R) (n : Int) (hn : 0<n)
    (h0 : P 0=(1,0)) (hN : P (10*n)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<10*n → 0<(P j).2)
    (c q d r : ComplexPair R) (hq : q≠0) (hr : r≠0)
    (s k t l : Int) (e f : Int → Int)
    (x : Anchored P n (unitPhase5 P n hn h0 hN ha hu hs) c q s k e)
    (y : Anchored P n (unitPhase5 P n hn h0 hN ha hu hs) d r t l f) :
    let w := unitPhase5 P n hn h0 hN ha hu hs
    (∀ v, v∈vertices w c q ↔ v∈vertices w d r) ↔ s=t ∧ e=f := by
  dsimp only
  let w := unitPhase5 P n hn h0 hN ha hu hs
  constructor
  · intro hv
    obtain ⟨hc,p,_,hp⟩ := same_vertex_set_cyclic w c q d r hq hr
      (phase5_circle_injective P n hn h0 hN ha hu hs) hv
    let l' := (p+l)%5
    have shift (j : Int) : d+w.atIndex (l+j)*r=c+w.atIndex (l'+j)*q := by
      rw [hp]
      have h : w.atIndex (p+(l+j))=w.atIndex (l'+j) := by
        apply phase5_eq_of_mod
        unfold l'
        omega
      rw [h]
    obtain ⟨ht0,htN,_,_,her,hpos,hseg⟩ := y
    have transported : Anchored P n w c q t l' f := by
      refine ⟨ht0,htN,by dsimp [l']; omega,by dsimp [l']; omega,her,?_,?_⟩
      · have hh := shift 0
        simp only [Int.add_zero] at hh
        have eq : w.atIndex l*r=w.atIndex l'*q := by grind
        rwa [← eq]
      · intro j
        obtain ⟨a,b⟩ := hseg j
        rw [show l+j-1=l+(j-1) by omega,shift,show l'+(j-1)=l'+j-1 by omega] at a
        rw [shift] at b
        exact ⟨a,b⟩
    have eq := anchored_unique P n hn h0 hN ha hu hs c q hq s k t l' e f x transported
    exact ⟨eq.1,eq.2.2⟩
  · rintro ⟨rfl,rfl⟩ v
    rw [vertex_mem_iff,vertex_mem_iff]
    have shift := same_offsets_same_geometry P n hn h0 hN ha hu hs c q d r s k l e x y
    constructor
    · rintro ⟨i,he⟩
      have he' := shift (i-k)
      rw [show k+(i-k)=i by omega,he] at he'
      exact ⟨l+(i-k),he'.symm⟩
    · rintro ⟨i,he⟩
      have he' := shift (i-l)
      rw [show l+(i-l)=i by omega,he] at he'
      exact ⟨k+(i-l),he'⟩

end A401089.VertexRelabelling
