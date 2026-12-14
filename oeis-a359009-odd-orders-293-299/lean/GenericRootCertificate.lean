import GenericRangeClosure
import N106AlgebraicSeed
import N1155StereographicBridge
import PhaseRootRecurrence

namespace GeneralOddShell
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder A359IVT
open N1155 (steer sxNum syNum den den_positive steer_x_decreasing steer_y_increasing)
open N235 (cancel_pos_left sm sm_norm)
local notation "R" => RatCompletion
attribute [local instance] Ring.intCast
set_option maxRecDepth 1000000
set_option maxHeartbeats 12000000

theorem generic_steer_is_scaled (K t : R) (hk : 0<K) :
    steer K t = (N106.imaged K t).scalePow ((den K t)⁻¹) := by
  have hd := den_positive (t:=t) hk
  apply point_ext_rc
  · change sxNum K t / den K t = (den K t)⁻¹ * (N106.imaged K t).x
    simp [Field.div_eq_mul_inv,N106.imaged,sxNum]
    grind
  · change syNum K t / den K t = (den K t)⁻¹ * (N106.imaged K t).y
    simp [Field.div_eq_mul_inv,N106.imaged,syNum]
    grind

theorem generic_steer_unit (K t : R) (hk : 0<K) :
    (steer K t).normSq = 1 := by
  rw [generic_steer_is_scaled K t hk]
  have hd := den_positive (t:=t) hk
  have hi := Field.inv_mul_cancel (a:=den K t) (by grind : den K t ≠ 0)
  have mm : (N106.imaged K t).normSq = den K t * den K t := by
    grind [N106.imaged,Point.normSq,den]
  change (sm ((den K t)⁻¹) (N106.imaged K t)).normSq=1
  rw [sm_norm,mm]
  grind


def steerDen (K t : Int) : Int := K*K+t*t
def steerXd (K t : Int) : Int := K*K-t*t
def steerYd (K t : Int) : Int := 2*K*t
def rawSign (K : Int) (n : Nat) (t : Int) : Int := (N106.powInt (N106.rawInt K t) n).2

theorem generic_imaged_y_cast (K t : Int) (n : Nat) :
    ((N106.powInt (N106.rawInt K t) n).2:R)=((N106.imaged (K:R) (t:R)).cpow n).y := by
  exact congrArg Point.y ((N106.powInt_cast (N106.rawInt K t) n).trans
    (congrArg (fun a : Point R=>a.cpow n) (N106.rawInt_cast K t)))

theorem generic_parameter_exists (K lo hi : Int) (n : Nat)
    (lh : lo≤hi) (ls : rawSign K n lo<0) (us : 0<rawSign K n hi) :
    ∃ t : R, (lo:R)≤t ∧ t≤(hi:R) ∧ ((N106.imaged (K:R) t).cpow n).y=0 := by
  let f := fun t : R=>((N106.imaged (K:R) t).cpow n).y
  have cont : SeqContinuous f := by
    intro p a h
    exact (N106.limits_cpow (fun i=>N106.imaged (K:R) (p i)) (N106.imaged (K:R) a)
      (N106.imaged_x_limit _ _ _ h) (N106.imaged_y_limit _ _ _ h) n).2
  have a : ((rawSign K n lo):R)<0 := neg_intCast_of_neg _ ls
  have b : 0<((rawSign K n hi):R) := pos_intCast_of_pos _ us
  change ((N106.powInt (N106.rawInt K lo) n).2:R)<0 at a
  change 0<((N106.powInt (N106.rawInt K hi) n).2:R) at b
  rw [generic_imaged_y_cast] at a b
  exact ivt f _ _ cont (castLE _ _ lh) (by grind) (by grind)

theorem generic_seed_enclosure (B : V) (K₀ lo hi S₀ : Int) (t : R)
    (kp : 0<K₀) (lp : 0≤lo) (huK : hi≤K₀) (sp : 0≤S₀)
    (hl : (lo:R)≤t) (hu : t≤(hi:R))
    (c1 : B.x.lo*steerDen K₀ hi≤S₀*steerXd K₀ hi)
    (c2 : S₀*steerXd K₀ lo≤B.x.hi*steerDen K₀ lo)
    (c3 : B.y.lo*steerDen K₀ lo≤S₀*steerYd K₀ lo)
    (c4 : S₀*steerYd K₀ hi≤B.y.hi*steerDen K₀ hi) :
    Covers B ((steer (K₀:R) t).scalePow (S₀:R)) := by
  let K := (K₀:R)
  let L := (lo:R)
  let U := (hi:R)
  let S := (S₀:R)
  have hk : 0<K := pos_intCast_of_pos _ kp
  have hL : 0≤L := nonneg_intCast_of_nonneg _ lp
  have hU : U≤K := castLE _ _ huK
  have hs : 0≤S := nonneg_intCast_of_nonneg _ sp
  have h2 : ((2:Int):R)=(2:R) := Ring.intCast_ofNat 2
  have hn1 := castLE (F:=R) _ _ c1
  have hn2 := castLE (F:=R) _ _ c2
  have hn3 := castLE (F:=R) _ _ c3
  have hn4 := castLE (F:=R) _ _ c4
  simp only [steerDen,steerXd,steerYd,Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul,h2] at hn1 hn2 hn3 hn4
  have x1 := Lean.Grind.Field.div_mul_cancel (x:=sxNum K U) (y:=den K U)
    (show den K U ≠ 0 by have := den_positive (t:=U) hk;grind)
  have x2 := Lean.Grind.Field.div_mul_cancel (x:=sxNum K L) (y:=den K L)
    (show den K L ≠ 0 by have := den_positive (t:=L) hk;grind)
  have y1 := Lean.Grind.Field.div_mul_cancel (x:=syNum K L) (y:=den K L)
    (show den K L ≠ 0 by have := den_positive (t:=L) hk;grind)
  have y2 := Lean.Grind.Field.div_mul_cancel (x:=syNum K U) (y:=den K U)
    (show den K U ≠ 0 by have := den_positive (t:=U) hk;grind)
  have outx1 : (B.x.lo:R)≤S*(steer K U).x := by
    apply cancel_pos_left (p:=den K U) (den_positive hk)
    change den K U * (B.x.lo:R) ≤ den K U * (S*(sxNum K U / den K U))
    have href : den K U * (S*(sxNum K U / den K U))=S*sxNum K U := by grind
    rw [href]
    dsimp [den,sxNum,K,U,S]; grind
  have outx2 : S*(steer K L).x≤(B.x.hi:R) := by
    apply cancel_pos_left (p:=den K L) (den_positive hk)
    change den K L * (S*(sxNum K L / den K L)) ≤ den K L * (B.x.hi:R)
    have href : den K L * (S*(sxNum K L / den K L))=S*sxNum K L := by grind
    rw [href]
    dsimp [den,sxNum,K,L,S]; grind
  have outy1 : (B.y.lo:R)≤S*(steer K L).y := by
    apply cancel_pos_left (p:=den K L) (den_positive hk)
    change den K L * (B.y.lo:R) ≤ den K L * (S*(syNum K L / den K L))
    have href : den K L * (S*(syNum K L / den K L))=S*syNum K L := by grind
    rw [href]
    dsimp [den,syNum,K,L,S]; grind
  have outy2 : S*(steer K U).y≤(B.y.hi:R) := by
    apply cancel_pos_left (p:=den K U) (den_positive hk)
    change den K U * (S*(syNum K U / den K U)) ≤ den K U * (B.y.hi:R)
    have href : den K U * (S*(syNum K U / den K U))=S*syNum K U := by grind
    rw [href]
    dsimp [den,syNum,K,U,S]; grind
  have ht : 0≤t := by grind
  have h1 := mul_le_mul_of_nonneg_left (steer_x_decreasing hk ht hu) hs
  have h2 := mul_le_mul_of_nonneg_left (steer_x_decreasing hk hL hl) hs
  have h3 := mul_le_mul_of_nonneg_left (steer_y_increasing hk hL hl (by grind)) hs
  have h4 := mul_le_mul_of_nonneg_left (steer_y_increasing hk ht hu hU) hs
  exact ⟨⟨Std.le_trans outx1 h1,Std.le_trans h2 outx2⟩,
         ⟨Std.le_trans outy1 h3,Std.le_trans h4 outy2⟩⟩

structure RootCertificate (n : Nat) where
  K : Int
  lo : Int
  hi : Int
  S : Int
  table : Nat→V
  kp : 0<K
  lp : 0≤lo
  lhi : lo≤hi
  hiK : hi≤K
  sp : 0<S
  lowerSign : rawSign K n lo<0
  upperSign : 0<rawSign K n hi
  seedXlow : (table 1).x.lo*steerDen K hi≤S*steerXd K hi
  seedXhigh : S*steerXd K lo≤(table 1).x.hi*steerDen K lo
  seedYlow : (table 1).y.lo*steerDen K lo≤S*steerYd K lo
  seedYhigh : S*steerYd K hi≤(table 1).y.hi*steerDen K hi
  row0 : Covers (table 0) ((Point.one : Point R).scalePow (S:R))
  recurrence : (List.range n).all (rootNextCheck S table)=true
  lastPositive : 0<(table n).x.lo
  early : ∀ k,0<k→k<n→(table k).x.hi<S

theorem primitive_faithful {n : Nat} (a : Point R) (ua : a.normSq=1)
    (primitive : ∀ k,0<k→k<n→a.cpow k≠Point.one) :
    Function.Injective (fun i : Fin n=>a.cpow i.val) := by
  have LT (i j : Nat) (h : i<j) (hj : j<n) (eq : a.cpow i=a.cpow j) : False := by
    let d := j-i
    have z : i+d=j := by dsimp [d];omega
    have k : turn (a.cpow i) Point.one=turn (a.cpow i) (a.cpow d) := by
      rw [turn_one_right,←turn_pows,z,eq]
    have Q := turn_injective _ (cpow_unit a ua i) k
    exact primitive d (by dsimp [d];omega) (by dsimp [d];omega) Q.symm
  intro i j h
  apply Fin.ext
  by_cases e : i.val=j.val
  · exact e
  · by_cases z : i.val<j.val
    · exact False.elim (LT i.val j.val z j.isLt h)
    · exact False.elim (LT j.val i.val (by omega) i.isLt h.symm)

theorem RootCertificate.polygon {n : Nat} (C : RootCertificate n) :
    ∃ P : Polygon n, ∀ i : Fin n,Covers (C.table i.val) ((P.vert i).scalePow (C.S:R)) := by
  obtain ⟨t,l,u,zeroY⟩ :=
    generic_parameter_exists C.K C.lo C.hi n C.lhi C.lowerSign C.upperSign
  let a := steer (C.K:R) t
  have hk : 0<(C.K:R) := pos_intCast_of_pos _ C.kp
  have ua : a.normSq=1 := generic_steer_unit _ _ hk
  have cover := generic_seed_enclosure (C.table 1) C.K C.lo C.hi C.S t C.kp C.lp C.hiK
    (by have := C.sp;omega) l u C.seedXlow C.seedXhigh C.seedYlow C.seedYhigh
  have T := root_table_covers_of_recurrence C.S C.sp C.table a C.row0 cover n C.recurrence
  have y0 : (a.cpow n).y=0 := by
    unfold a
    rw [generic_steer_is_scaled _ _ hk,Point.cpow_scalePow]
    simp [Point.scalePow,zeroY]
    grind
  have norm := cpow_unit a ua n
  have xpos : 0<(a.cpow n).x := by
    have B := (T n (by omega)).1.1
    change ((C.table n).x.lo:R)≤(C.S:R)*(a.cpow n).x at B
    have h : 0<((C.table n).x.lo:R) := pos_intCast_of_pos _ C.lastPositive
    exact Recovery1155.scaled_pos_cut1155 _ _ (pos_intCast_of_pos C.S C.sp) (by grind only)
  have xn := norm
  simp only [Point.normSq,y0] at xn
  have X : (a.cpow n).x=1 := by
    have f : (a.cpow n).x+1≠0 := by grind only
    have Q := zero_factor_right _ _ f (show ((a.cpow n).x+1)*((a.cpow n).x-1)=0 by grind only)
    grind only
  have period : a.cpow n=Point.one := point_ext_rc _ _ X y0
  have primitive (k : Nat) (kl : 0<k) (kh : k<n) : a.cpow k≠Point.one := by
    intro eq
    have hx := (T k (by omega)).1.2
    rw [eq] at hx
    change (C.S:R)*1≤((C.table k).x.hi:R) at hx
    have gt : ((C.table k).x.hi:R)<(C.S:R) := by
      have H : 0<C.S-(C.table k).x.hi := by have := C.early k kl kh;omega
      have b : 0<((C.S-(C.table k).x.hi:Int):R) := pos_intCast_of_pos _ H
      rw [Ring.intCast_sub] at b
      grind only
    grind only
  let P : Polygon n := ⟨a,ua,period,primitive_faithful a ua primitive⟩
  exact ⟨P,fun i=>T i.val (by have := i.isLt;omega)⟩

def RootCertificate.vertexBoxes {n : Nat} (C : RootCertificate n) (i : Fin n) : V :=
  C.table i.val

structure OddOrderCertificate (n : Nat) where
  root : RootCertificate n
  odd : n%2=1
  large : 6<n
  ordered : ∀ j<n,(halfBox (by omega : 0<n) root.vertexBoxes (j+1)).x.hi<
    (halfBox (by omega : 0<n) root.vertexBoxes j).x.lo
  above : ∀ j,0<j→j<n→0<(halfBox (by omega : 0<n) root.vertexBoxes j).y.lo
  c3 : 0<(halfBox (by omega : 0<n) root.vertexBoxes 3).x.lo
  cuts : Nat→Nat→Recovery1155.Cut
  cutsOK : ∀ d e,0<d→d≤e→e≤n/2→
    genericRootCutOK n root.S (halfBox (by omega : 0<n) root.vertexBoxes) d e (cuts d e)=true
  residual : ∀ d e i,0<d→d≤e→e≤n/2→i<shellSlots n d e→CutHits (cuts d e) i→
    ResidualCertificate root.S root.vertexBoxes (0,d) (normalizedOther n d e i)

theorem OddOrderCertificate.no_digon {n : Nat} (C : OddOrderCertificate n) :
    ∃ P : Polygon n, ∀ w,away P.carriers w→¬twoBoundaryEdges (regularBoundary P.carriers P.marks w) := by
  obtain ⟨P,cover⟩ := C.root.polygon
  exact ⟨P,no_odd_digon_from_checked_rows P C.odd C.large C.root.S C.root.sp C.root.vertexBoxes
    cover C.ordered C.above C.c3 C.cuts C.cutsOK C.residual⟩

#print axioms RootCertificate.polygon
#print axioms OddOrderCertificate.no_digon
end GeneralOddShell
