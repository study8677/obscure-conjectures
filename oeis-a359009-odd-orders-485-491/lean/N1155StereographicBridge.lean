import N1155SteerSeed
import N235ConditionalClearance

namespace N1155
open IntCap
open N235 (cancel_pos_left sm)
set_option maxRecDepth 1000000
open Lean.Grind
open Lean.Grind.OrderedRing
attribute [local instance] Ring.intCast

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

def den (K t : F) : F := K*K+t*t
def sxNum (K t : F) : F := K*K-t*t
def syNum (K t : F) : F := 2*K*t
def steer (K t : F) : Point F := ⟨sxNum K t / den K t, syNum K t / den K t⟩

theorem den_positive {K t : F} (hK : 0<K) : 0<den K t := by
  have a := mul_pos hK hK
  have b := zsq_nonneg t
  unfold den
  grind

theorem div_le_div_pp {a b c d : F} (hc : 0<c) (hd : 0<d) (h : a*d≤b*c) :
    a/c≤b/d := by
  have ha := Lean.Grind.Field.div_mul_cancel (x:=a) (y:=c) (by grind : c≠0)
  have hb := Lean.Grind.Field.div_mul_cancel (x:=b) (y:=d) (by grind : d≠0)
  apply cancel_pos_left (p:=c) hc
  apply cancel_pos_left (p:=d) hd
  grind

theorem steer_x_decreasing {K s t : F} (hK : 0<K) (hs : 0≤s) (hst : s≤t) :
    (steer K t).x ≤ (steer K s).x := by
  change sxNum K t / den K t ≤ sxNum K s / den K s
  apply div_le_div_pp (den_positive hK) (den_positive hK)
  have h₁ := square_mono_nonneg s t hs hst
  have h₂ := mul_nonneg (zsq_nonneg K) (show 0≤t*t-s*s by grind)
  unfold sxNum den
  grind

theorem steer_y_increasing {K s t : F} (hK : 0<K) (hs : 0≤s)
    (hst : s≤t) (ht : t≤K) : (steer K s).y ≤ (steer K t).y := by
  change syNum K s / den K s ≤ syNum K t / den K t
  apply div_le_div_pp (den_positive hK) (den_positive hK)
  have h1 := mul_le_mul_of_nonneg_right (show s≤K by grind) (show 0≤t by grind)
  have h2 := mul_le_mul_of_nonneg_left ht (show 0≤K by grind)
  have hp : 0≤K*K-s*t := by grind
  have h3 := mul_nonneg (show 0≤t-s by grind) hp
  have h4 := mul_nonneg (show 0≤K by grind) h3
  unfold syNum den
  grind

theorem seedBox_from_parameter (t : F) (hl : (lowerT:F)≤t) (hu : t≤(upperT:F)) :
    Covers seedBox (sm (seedScale:F) (steer (denomT:F) t)) := by
  let K := (denomT:F)
  let L := (lowerT:F)
  let U := (upperT:F)
  let S := (seedScale:F)
  have hk : 0<K := pos_intCast_of_pos _ (by decide)
  have hL : 0≤L := nonneg_intCast_of_nonneg _ (by decide)
  have hU : U≤K := castLE _ _ (by decide)
  have hs : 0≤S := nonneg_intCast_of_nonneg _ (by decide)
  have h2 : ((2:Int):F)=(2:F) := Ring.intCast_ofNat 2
  have hn1 := castLE (F:=F) _ _ (show seedBox.x.lo*wz upperT ≤ seedScale*vx upperT by
    have := seedCoordCertificate.1;omega)
  have hn2 := castLE (F:=F) _ _ (show seedScale*vx lowerT ≤ seedBox.x.hi*wz lowerT by
    have := seedCoordCertificate.2.1;omega)
  have hn3 := castLE (F:=F) _ _ (show seedBox.y.lo*wz lowerT ≤ seedScale*vy lowerT by
    have := seedCoordCertificate.2.2.1;omega)
  have hn4 := castLE (F:=F) _ _ (show seedScale*vy upperT ≤ seedBox.y.hi*wz upperT by
    have := seedCoordCertificate.2.2.2;omega)
  simp only [wz,vx,vy,Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul,h2] at hn1 hn2 hn3 hn4
  have x1 := Lean.Grind.Field.div_mul_cancel (x:=sxNum K U) (y:=den K U)
    (show den K U ≠ 0 by have := den_positive (t:=U) hk;grind)
  have x2 := Lean.Grind.Field.div_mul_cancel (x:=sxNum K L) (y:=den K L)
    (show den K L ≠ 0 by have := den_positive (t:=L) hk;grind)
  have y1 := Lean.Grind.Field.div_mul_cancel (x:=syNum K L) (y:=den K L)
    (show den K L ≠ 0 by have := den_positive (t:=L) hk;grind)
  have y2 := Lean.Grind.Field.div_mul_cancel (x:=syNum K U) (y:=den K U)
    (show den K U ≠ 0 by have := den_positive (t:=U) hk;grind)
  have outx1 : (seedBox.x.lo:F)≤S*(steer K U).x := by
    apply cancel_pos_left (p:=den K U) (den_positive hk)
    change den K U * (seedBox.x.lo:F) ≤ den K U * (S*(sxNum K U / den K U))
    have href : den K U * (S*(sxNum K U / den K U))=S*sxNum K U := by grind
    rw [href]
    dsimp [den,sxNum,K,U,S]; grind
  have outx2 : S*(steer K L).x≤(seedBox.x.hi:F) := by
    apply cancel_pos_left (p:=den K L) (den_positive hk)
    change den K L * (S*(sxNum K L / den K L)) ≤ den K L * (seedBox.x.hi:F)
    have href : den K L * (S*(sxNum K L / den K L))=S*sxNum K L := by grind
    rw [href]
    dsimp [den,sxNum,K,L,S]; grind
  have outy1 : (seedBox.y.lo:F)≤S*(steer K L).y := by
    apply cancel_pos_left (p:=den K L) (den_positive hk)
    change den K L * (seedBox.y.lo:F) ≤ den K L * (S*(syNum K L / den K L))
    have href : den K L * (S*(syNum K L / den K L))=S*syNum K L := by grind
    rw [href]
    dsimp [den,syNum,K,L,S]; grind
  have outy2 : S*(steer K U).y≤(seedBox.y.hi:F) := by
    apply cancel_pos_left (p:=den K U) (den_positive hk)
    change den K U * (S*(syNum K U / den K U)) ≤ den K U * (seedBox.y.hi:F)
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

#print axioms den
#print axioms sxNum
#print axioms syNum
#print axioms steer
#print axioms den_positive
#print axioms div_le_div_pp
#print axioms steer_x_decreasing
#print axioms steer_y_increasing
#print axioms seedBox_from_parameter

end N1155
