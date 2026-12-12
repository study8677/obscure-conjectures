import ShiftedBlocks

namespace EquilateralChord.TripleBlocks
open Lean.Grind A401089
open PrimitivePolynomial PolynomialFrobenius RootCharacterSum CRTCharacter GramTensor GenericGram TreeReduction
open ZeroRootBlocks ShiftedPhases ShiftedBlocks
attribute [local instance] Semiring.natCast Ring.intCast
variable {A : Type} [CommRing A]

def Gap (k a b : Nat) : Prop := b=a+4*k ∨ b=a+8*k ∨ a=b+4*k ∨ a=b+8*k

theorem gap_symm (k a b : Nat) (g : Gap k a b) : Gap k b a := by
  simp only [Gap] at *
  omega

theorem gap_flip (k a b : Nat) (ha : a≤12*k) (hb : b≤12*k) (g : Gap k a b) :
    Gap k (12*k-a) (12*k-b) := by
  simp only [Gap] at *
  omega

theorem zero_implies_gap (w : A) (k a b c : Nat) (hk : 0<k)
    (root : IsExactRoot w (12*k))
    (hInt : ∀ c : Int,c≠0→(c:A)≠0) (dom : ∀ x y : A,x*y=0→x=0∨y=0)
    (bnd : a<12*k ∧ b<12*k ∧ c<12*k) (z : w^a+w^b+w^c=0) :
    Gap k a b := by
  have R : IsExactRoot w (3*(4*k)) := by rwa [show 3*(4*k)=12*k by omega]
  rcases Nat.le_total a b with h|h
  · have h' := zero_three_spacing w (4*k) a b c (by omega) R hInt dom h (by omega) z
    simp only [Gap]
    omega
  · have h' := zero_three_spacing w (4*k) b a c (by omega) R hInt dom h (by omega) (by grind)
    simp only [Gap]
    omega

theorem lo_three_impossible (k a b c : Nat) (hk : 0<k)
    (ha : 0<a ∧ a<6*k) (hb : 0<b ∧ b<6*k) (hc : 0<c ∧ c<6*k)
    (ab : Gap k a b) (ac : Gap k a c) (bc : Gap k b c) : False := by
  simp only [Gap] at *
  omega

theorem two_lo_implies_shape (k : Nat) (a b c x y z : Int) (hk : 0<k)
    (valid : ValidOffsets k (x,y,z)) (hxy : x≤y) (hyz : y≤z)
    (am : a∈[x,y,z]) (bm : b∈[x,y,z]) (cm : c∈[x,y,z])
    (ab : Gap k (lo k a) (lo k b)) (ac : Gap k (lo k a) (hi k c))
    (bc : Gap k (lo k b) (hi k c)) :
    z-x=4*(k:Int) ∧ y= -2*(k:Int)-x := by
  simp only [ValidOffsets] at valid
  have bh (t : Int) (h : t∈[x,y,z]) : -3*(k:Int)<t ∧ t<3*(k:Int) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> omega
  have pa := phase_bounds k a (bh a am)
  have pb := phase_bounds k b (bh b bm)
  have pc := phase_bounds k c (bh c cm)
  simp only [Gap] at ab ac bc
  have shape :
      (b=a+4*(k:Int) ∧ c= -2*(k:Int)-a ∧ a< -k ∧ -k<c ∧ c<k ∧ (k:Int)<b) ∨
      (a=b+4*(k:Int) ∧ c= -2*(k:Int)-b ∧ b< -k ∧ -k<c ∧ c<k ∧ (k:Int)<a) := by
    simp only [lo,hi] at *
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at am bm cm
  rcases shape with sh|sh <;>
    rcases am with h1|h1|h1 <;> rcases bm with h2|h2|h2 <;>
    rcases cm with h3|h3|h3 <;> omega

theorem flip_lo (k : Nat) (a : Int) :
    12*k-lo k a=hi k a := rfl

theorem flip_hi (k : Nat) (a : Int) (h : -3*(k:Int)<a ∧ a<3*(k:Int)) :
    12*k-hi k a=lo k a := by
  have e := phase_bounds k a h
  simp only [hi]
  omega

theorem three_block_shifted (w : A) (k : Nat) (hk : 0<k)
    (root : IsExactRoot w (12*k))
    (hInt : ∀ c : Int,c≠0→(c:A)≠0) (dom : ∀ x y : A,x*y=0→x=0∨y=0)
    (x y z : Int) (valid : ValidOffsets k (x,y,z)) (hxy : x≤y) (hyz : y≤z)
    (i j l : Nat) (im : i∈shifted k x y z) (jm : j∈shifted k x y z)
    (lm : l∈shifted k x y z) (zero : w^i+w^j+w^l=0) :
    z-x=4*(k:Int) ∧ y= -2*(k:Int)-x := by
  have vt := valid
  simp only [ValidOffsets] at vt
  have bh (t : Int) (h : t∈[x,y,z]) : -3*(k:Int)<t ∧ t<3*(k:Int) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> omega
  obtain ⟨a,am,ea⟩ := (shift_members k x y z i).mp im
  obtain ⟨b,bm,eb⟩ := (shift_members k x y z j).mp jm
  obtain ⟨c,cm,ec⟩ := (shift_members k x y z l).mp lm
  have ha := bh a am
  have hb := bh b bm
  have hc := bh c cm
  have pa := phase_bounds k a ha
  have pb := phase_bounds k b hb
  have pc := phase_bounds k c hc
  have ia : i<12*k := by rcases ea with h|h <;> omega
  have ib : j<12*k := by rcases eb with h|h <;> omega
  have ic : l<12*k := by rcases ec with h|h <;> omega
  have ij := zero_implies_gap w k i j l hk root hInt dom (by omega) zero
  have il := zero_implies_gap w k i l j hk root hInt dom (by omega) (by grind)
  have jl := zero_implies_gap w k j l i hk root hInt dom (by omega) (by grind)
  have ij' := gap_flip k i j (by omega) (by omega) ij
  have il' := gap_flip k i l (by omega) (by omega) il
  have jl' := gap_flip k j l (by omega) (by omega) jl
  rcases ea with rfl|rfl <;> rcases eb with rfl|rfl <;> rcases ec with rfl|rfl <;>
    simp only [flip_lo,flip_hi k _ ha,flip_hi k _ hb,flip_hi k _ hc] at ij' il' jl'
  · exact False.elim (lo_three_impossible k _ _ _ hk (by omega) (by omega) (by omega) ij il jl)
  · exact two_lo_implies_shape k a b c x y z hk valid hxy hyz am bm cm ij il jl
  · exact two_lo_implies_shape k a c b x y z hk valid hxy hyz am cm bm il ij (gap_symm _ _ _ jl)
  · exact two_lo_implies_shape k b c a x y z hk valid hxy hyz bm cm am jl'
      (gap_symm _ _ _ ij') (gap_symm _ _ _ il')
  · exact two_lo_implies_shape k b c a x y z hk valid hxy hyz bm cm am jl
      (gap_symm _ _ _ ij) (gap_symm _ _ _ il)
  · exact two_lo_implies_shape k a c b x y z hk valid hxy hyz am cm bm il' ij' (gap_symm _ _ _ jl')
  · exact two_lo_implies_shape k a b c x y z hk valid hxy hyz am bm cm ij' il' jl'
  · exact False.elim (lo_three_impossible k _ _ _ hk (by omega) (by omega) (by omega) ij' il' jl')

end EquilateralChord.TripleBlocks
