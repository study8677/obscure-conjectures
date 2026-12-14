import IntCap
namespace N1155
open IntCap
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def seedScale : Int := 100000000000000000000000000000
def seedBox : V := ⟨⟨(99998520330569297156863584332),(99998520330569297156863584333)⟩,⟨(543996044764063032619622014),(543996044764063032619622015)⟩⟩
def denomT : Int := 1000000000000000000000000000000000000000
def lowerT : Int := 2720000347327142368539845839246779932
def upperT : Int := 2720000347327142368539845839246779933
def vx (t : Int) : Int := denomT*denomT-t*t
def vy (t : Int) : Int := 2*t*denomT
def wz (t : Int) : Int := denomT*denomT+t*t

theorem seedCoordCertificate :
    seedBox.x.lo*wz upperT < seedScale*vx upperT ∧
    seedScale*vx lowerT < seedBox.x.hi*wz lowerT ∧
    seedBox.y.lo*wz lowerT < seedScale*vy lowerT ∧
    seedScale*vy upperT < seedBox.y.hi*wz upperT := by
  decide +kernel

end N1155
