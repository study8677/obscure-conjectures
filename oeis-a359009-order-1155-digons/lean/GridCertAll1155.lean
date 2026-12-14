import GridCert00
import GridCert01
import GridCert02
import GridCert03
import GridCert04
import GridCert05
import GridCert06
import GridCert07
import GridCert08
import GridCert09
import GridCert10
import GridCert11
import GridCert12
import GridCert13
import GridCert14
import GridCert15
import GridCert16
import GridCert17
import GridCert18
import GridCert19
import GridCert20
import GridCert21
import GridCert22
import GridCert23
import GridCert24
import GridCert25
import GridCert26
import GridCert27

namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridCases1155 : List GridWitness1155 := gridPart00++gridPart01++gridPart02++gridPart03++gridPart04++gridPart05++gridPart06++gridPart07++gridPart08++gridPart09++gridPart10++gridPart11++gridPart12++gridPart13++gridPart14++gridPart15++gridPart16++gridPart17++gridPart18++gridPart19++gridPart20++gridPart21++gridPart22++gridPart23++gridPart24++gridPart25++gridPart26++gridPart27
theorem gridCases1155_pass : gridCases1155.all GridWitness1155.ok=true := by
  simp only [gridCases1155,List.all_append,gridCheck00,gridCheck01,gridCheck02,gridCheck03,gridCheck04,gridCheck05,gridCheck06,gridCheck07,gridCheck08,gridCheck09,gridCheck10,gridCheck11,gridCheck12,gridCheck13,gridCheck14,gridCheck15,gridCheck16,gridCheck17,gridCheck18,gridCheck19,gridCheck20,gridCheck21,gridCheck22,gridCheck23,gridCheck24,gridCheck25,gridCheck26,gridCheck27,Bool.and_self]
theorem gridCases1155_count : gridCases1155.length=163 := by decide +kernel
#print axioms gridCases1155_pass
end Recovery1155
