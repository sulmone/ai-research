import Model
open Model

open Ledger
namespace CoverChecker
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def c : Q := (3886273 / 2000000)
def ceiling : Q := (499999987587 / 500000000000)
def cut : Q := (25714102890640928261 / 18446744073709551616)
theorem cutBracket :
    (0 : Q) < (cut : Q) ∧
    ((cut ^ 2) : Q) ≤ ((3886273 / 2000000) : Q) ∧
    ((3886273 / 2000000) : Q) < (((cut + (1 / 18446744073709551616)) ^ 2) : Q) := by decide +kernel

def s : Q := (9091308263050402023 / 4611686018427387904)
theorem sBracket :
    (0 : Q) < (s : Q) ∧
    ((s ^ 2) : Q) ≤ ((3886273 / 1000000) : Q) ∧
    ((3886273 / 1000000) : Q) < (((s + (1 / 18446744073709551616)) ^ 2) : Q) := by decide +kernel

def cutoffOne : Q := (((9 * c) * (((c ^ 2) / 2) - ((4 * cut) / 3))) / 2)
theorem unchangedCutoff :
    (cutoffOne : Q) < (1 : Q) ∧
    ((up (cutoffOne * (10 ^ 12))) : Q) = (255945887190 : Q) ∧
    (ceiling : Q) < (1 : Q) := by decide +kernel

def edge00 : Q := 0
def edge01 : Q := (3886273 / 8000000)
theorem interval01 :
    (edge00 : Q) < (edge01 : Q) := by decide +kernel

theorem area01 :
    9*(vertexProduct edge00 edge01 c)^2 ≤ 4*c := by decide +kernel

theorem piece01 : Covered c s ceiling edge00 edge01 := single (area_cell area01)
def edge02 : Q := (11658819 / 16000000)
theorem interval02 :
    (edge01 : Q) < (edge02 : Q) := by decide +kernel

theorem area02 :
    9*(vertexProduct edge01 edge02 c)^2 ≤ 4*c := by decide +kernel

theorem piece02 : Covered c s ceiling edge01 edge02 := single (area_cell area02)
def edge03 : Q := (27203911 / 32000000)
theorem interval03 :
    (edge02 : Q) < (edge03 : Q) := by decide +kernel

theorem area03 :
    9*(vertexProduct edge02 edge03 c)^2 ≤ 4*c := by decide +kernel

theorem piece03 : Covered c s ceiling edge02 edge03 := single (area_cell area03)
def edge04 : Q := (2786457741 / 3276800000)
theorem interval04 :
    (edge03 : Q) < (edge04 : Q) := by decide +kernel

theorem area04 :
    9*(vertexProduct edge03 edge04 c)^2 ≤ 4*c := by decide +kernel

theorem piece04 : Covered c s ceiling edge03 edge04 := single (area_cell area04)
def edge05 : Q := (27868463683 / 32768000000)
theorem interval05 :
    (edge04 : Q) < (edge05 : Q) := by decide +kernel

theorem area05 :
    9*(vertexProduct edge04 edge05 c)^2 ≤ 4*c := by decide +kernel

theorem piece05 : Covered c s ceiling edge04 edge05 := single (area_cell area05)
def edge06 : Q := (55740813639 / 65536000000)
theorem interval06 :
    (edge05 : Q) < (edge06 : Q) := by decide +kernel

theorem area06 :
    9*(vertexProduct edge05 edge06 c)^2 ≤ 4*c := by decide +kernel

theorem piece06 : Covered c s ceiling edge05 edge06 := single (area_cell area06)
def edge07 : Q := (111485513551 / 131072000000)
theorem interval07 :
    (edge06 : Q) < (edge07 : Q) := by decide +kernel

theorem area07 :
    9*(vertexProduct edge06 edge07 c)^2 ≤ 4*c := by decide +kernel

theorem piece07 : Covered c s ceiling edge06 edge07 := single (area_cell area07)
def edge08 : Q := (1783799307 / 2097152000)
theorem interval08 :
    (edge07 : Q) < (edge08 : Q) := by decide +kernel

theorem area08 :
    9*(vertexProduct edge07 edge08 c)^2 ≤ 4*c := by decide +kernel

theorem piece08 : Covered c s ceiling edge07 edge08 := single (area_cell area08)
def edge09 : Q := (445953713023 / 524288000000)
theorem interval09 :
    (edge08 : Q) < (edge09 : Q) := by decide +kernel

theorem area09 :
    9*(vertexProduct edge08 edge09 c)^2 ≤ 4*c := by decide +kernel

theorem piece09 : Covered c s ceiling edge08 edge09 := single (area_cell area09)
def edge10 : Q := (356763747673 / 419430400000)
theorem interval10 :
    (edge09 : Q) < (edge10 : Q) := by decide +kernel

theorem area10 :
    9*(vertexProduct edge09 edge10 c)^2 ≤ 4*c := by decide +kernel

theorem piece10 : Covered c s ceiling edge09 edge10 := single (area_cell area10)
def edge11 : Q := (7135278839733 / 8388608000000)
theorem interval11 :
    (edge10 : Q) < (edge11 : Q) := by decide +kernel

theorem area11 :
    9*(vertexProduct edge10 edge11 c)^2 ≤ 4*c := by decide +kernel

theorem piece11 : Covered c s ceiling edge10 edge11 := single (area_cell area11)
def edge12 : Q := (5708223849041 / 6710886400000)
theorem interval12 :
    (edge11 : Q) < (edge12 : Q) := by decide +kernel

theorem area12 :
    9*(vertexProduct edge11 edge12 c)^2 ≤ 4*c := by decide +kernel

theorem piece12 : Covered c s ceiling edge11 edge12 := single (area_cell area12)
def edge13 : Q := (14270561565739 / 16777216000000)
theorem interval13 :
    (edge12 : Q) < (edge13 : Q) := by decide +kernel

def xl13 : Q := (111049721644621 / 140737488355328)
def xh13 : Q := (55524860822311 / 70368744177664)
def yl13 : Q := (145168427430363 / 140737488355328)
def yh13 : Q := (36292106857591 / 35184372088832)
theorem bounds13 :
    Direct c s ceiling edge12 edge13 xl13 xh13 yl13 yh13 := by decide +kernel

def upper13 : Q := (1083636873386655207909151954223554552986133711636378425564284008761973190381044622645435113400928786797674823713076792704803233327501458530928719506304002213868776622183150285309327027156588439 / 1083636900289570597777256988034584463903476544513758086815646082133815271548088498719386192594854170725097401335912055938077560697634778488637424324281012966906810071533624845359199568701423616)
theorem exactBound13 :
    directQ c (dQ c s edge12 edge13) xl13 xh13 yh13 = upper13 ∧
    upper13 ≤ ceiling := by decide +kernel

theorem grids13 :
    ((xh13 - xl13) : Q) = ((1 / 140737488355328) : Q) ∧
    ((yh13 - yl13) : Q) = ((1 / 140737488355328) : Q) := by decide +kernel

theorem peakBranch13 :
    9/4*(xh13+dQ c s edge12 edge13*xh13^3)^2 < rateQ c s edge12 edge13 := by decide +kernel

theorem piece13 : Covered c s ceiling edge12 edge13 := single (direct_cell bounds13)
def edge14 : Q := (3567641363003 / 4194304000000)
theorem interval14 :
    (edge13 : Q) < (edge14 : Q) := by decide +kernel

def xl14 : Q := (111049733077661 / 140737488355328)
def xh14 : Q := (55524866538831 / 70368744177664)
def yl14 : Q := (145168415091017 / 140737488355328)
def yh14 : Q := (72584207545509 / 70368744177664)
theorem bounds14 :
    Direct c s ceiling edge13 edge14 xl14 xh14 yl14 yh14 := by decide +kernel

def upper14 : Q := (135454660393242808013571066554598615685078635020749525792062481072998343030347543632419984049934042475544007982888500410000461878154297285006794729354856809072216860755275724679291808011540159083 / 135454696209979819936347451401226958950233107709213316267427243070189397687449315781831616483999676576261195490414072946654748638811327255452055566598834110898946591464449686117771145367659741184)
theorem exactBound14 :
    directQ c (dQ c s edge13 edge14) xl14 xh14 yh14 = upper14 ∧
    upper14 ≤ ceiling := by decide +kernel

theorem grids14 :
    ((xh14 - xl14) : Q) = ((1 / 140737488355328) : Q) ∧
    ((yh14 - yl14) : Q) = ((1 / 140737488355328) : Q) := by decide +kernel

theorem peakBranch14 :
    9/4*(xh14+dQ c s edge13 edge14*xh14^3)^2 < rateQ c s edge13 edge14 := by decide +kernel

theorem piece14 : Covered c s ceiling edge13 edge14 := single (direct_cell bounds14)
def edge15 : Q := (891911312319 / 1048576000000)
theorem interval15 :
    (edge14 : Q) < (edge15 : Q) := by decide +kernel

def xl15 : Q := (55524889404795 / 70368744177664)
def xh15 : Q := (111049778809591 / 140737488355328)
def yl15 : Q := (72584196708779 / 70368744177664)
def yh15 : Q := (145168393417559 / 140737488355328)
theorem bounds15 :
    Direct c s ceiling edge14 edge15 xl15 xh15 yl15 yh15 := by decide +kernel

def upper15 : Q := (8709808426454413655625693344813157993932256865756681164608502887910332438639315933820084768213757857934111416091933055153405410084684318198965903319950691855489957897835741898531597989691 / 8709814229929027407821952251697564399616340666853209186607246218408594182620375993674500771874095992830466123479233260306311560024179081666917659764229775987552828731958526752987644166144)
theorem exactBound15 :
    directQ c (dQ c s edge14 edge15) xl15 xh15 yh15 = upper15 ∧
    upper15 ≤ ceiling := by decide +kernel

theorem grids15 :
    ((xh15 - xl15) : Q) = ((1 / 140737488355328) : Q) ∧
    ((yh15 - yl15) : Q) = ((1 / 140737488355328) : Q) := by decide +kernel

theorem peakBranch15 :
    9/4*(xh15+dQ c s edge14 edge15*xh15^3)^2 < rateQ c s edge14 edge15 := by decide +kernel

theorem piece15 : Covered c s ceiling edge14 edge15 := single (direct_cell bounds15)
def edge16 : Q := (6968087489 / 8192000000)
theorem interval16 :
    (edge15 : Q) < (edge16 : Q) := by decide +kernel

def xl16 : Q := (111049961733615 / 140737488355328)
def xh16 : Q := (6940622608351 / 8796093022208)
def yl16 : Q := (36292076680775 / 35184372088832)
def yh16 : Q := (145168306723101 / 140737488355328)
theorem bounds16 :
    Direct c s ceiling edge15 edge16 xl16 xh16 yl16 yh16 := by decide +kernel

def upper16 : Q := (20645642683045832638342397617020911122624773739089041090663845894994504730462439455368814888289490330584707803218611088605722545092000355875121232989833751054327172685671034544430906340869929 / 20645689629513887059780194087991157511602865863298024122489029965738546951977440736267873917835120921989552158173174956879206249053536354897348957160182225138462570324093968714602557204332544)
theorem exactBound16 :
    directQ c (dQ c s edge15 edge16) xl16 xh16 yh16 = upper16 ∧
    upper16 ≤ ceiling := by decide +kernel

theorem grids16 :
    ((xh16 - xl16) : Q) = ((1 / 140737488355328) : Q) ∧
    ((yh16 - yl16) : Q) = ((1 / 140737488355328) : Q) := by decide +kernel

theorem peakBranch16 :
    9/4*(xh16+dQ c s edge15 edge16*xh16^3)^2 < rateQ c s edge15 edge16 := by decide +kernel

theorem piece16 : Covered c s ceiling edge15 edge16 := single (direct_cell bounds16)
def edge17 : Q := (11149717237 / 13107200000)
theorem interval17 :
    (edge16 : Q) < (edge17 : Q) := by decide +kernel

def xl17 : Q := (111052887714893 / 140737488355328)
def xh17 : Q := (55526443857447 / 70368744177664)
def yl17 : Q := (36292062080077 / 35184372088832)
def yh17 : Q := (145168248320309 / 140737488355328)
theorem bounds17 :
    Direct c s ceiling edge16 edge17 xl17 xh17 yl17 yh17 := by decide +kernel

def upper17 : Q := (1083820887238880499334238375134010489637539235144405745053539032635023624588946878690669719714203152829989212144327712399416619456238333102167454900360269879496186978306035206148801458936191383 / 1083822282931114121464393040928832458430899865559939153949533332533063929252567884081682914427924970271628978936398783410020635321639702431682313178552854072571634452525249261225344442115817472)
theorem exactBound17 :
    directQ c (dQ c s edge16 edge17) xl17 xh17 yh17 = upper17 ∧
    upper17 ≤ ceiling := by decide +kernel

theorem grids17 :
    ((xh17 - xl17) : Q) = ((1 / 140737488355328) : Q) ∧
    ((yh17 - yl17) : Q) = ((1 / 140737488355328) : Q) := by decide +kernel

theorem peakBranch17 :
    9/4*(xh17+dQ c s edge16 edge17*xh17^3)^2 < rateQ c s edge16 edge17 := by decide +kernel

theorem piece17 : Covered c s ceiling edge16 edge17 := single (direct_cell bounds17)
def edge18 : Q := (27876236229 / 32768000000)
theorem interval18 :
    (edge17 : Q) < (edge18 : Q) := by decide +kernel

def xl18 : Q := (3470494130765 / 4398046511104)
def xh18 : Q := (111055812184481 / 140737488355328)
def yl18 : Q := (145161545376877 / 140737488355328)
def yh18 : Q := (72580772688439 / 70368744177664)
theorem bounds18 :
    Direct c s ceiling edge17 edge18 xl18 xh18 yl18 yh18 := by decide +kernel

def upper18 : Q := (1971508831055680994162513337219644886138787189848756290949189237609011459200031941619682031427096278607392605385025359085253470389979641865687274758720510804055306687365578360336907189 / 1971772767552628892329653948830064025677473675578959778707819809420626552220743099860940530200089100238749843118667608905235689489663603917201457249495617366342313602012405893433393152)
theorem exactBound18 :
    directQ c (dQ c s edge17 edge18) xl18 xh18 yh18 = upper18 ∧
    upper18 ≤ ceiling := by decide +kernel

theorem grids18 :
    ((xh18 - xl18) : Q) = ((1 / 140737488355328) : Q) ∧
    ((yh18 - yl18) : Q) = ((1 / 140737488355328) : Q) := by decide +kernel

theorem peakBranch18 :
    9/4*(xh18+dQ c s edge17 edge18*xh18^3)^2 < rateQ c s edge17 edge18 := by decide +kernel

theorem piece18 : Covered c s ceiling edge17 edge18 := single (direct_cell bounds18)
def edge19 : Q := (13940061251 / 16384000000)
theorem interval19 :
    (edge18 : Q) < (edge19 : Q) := by decide +kernel

def xl19 : Q := (55530828294531 / 70368744177664)
def xh19 : Q := (111061656589063 / 140737488355328)
def yl19 : Q := (72577612887637 / 70368744177664)
def yh19 : Q := (145155225775275 / 140737488355328)
theorem bounds19 :
    Direct c s ceiling edge18 edge19 xl19 xh19 yl19 yh19 := by decide +kernel

def upper19 : Q := (8713169309126760065503062316727509704703338640555262378496877271659177914942003907250135785268290763029746413722942117440157181003366958930922788161046223895003541654745500282656416671875 / 8715405285807431851132612114166040182874553316428882235469430309732227455961583759134344517113484941805359141654629179982307566606548833868535201675185397618672504916946202961430028746752)
theorem exactBound19 :
    directQ c (dQ c s edge18 edge19) xl19 xh19 yh19 = upper19 ∧
    upper19 ≤ ceiling := by decide +kernel

theorem grids19 :
    ((xh19 - xl19) : Q) = ((1 / 140737488355328) : Q) ∧
    ((yh19 - yl19) : Q) = ((1 / 140737488355328) : Q) := by decide +kernel

theorem peakBranch19 :
    9/4*(xh19+dQ c s edge18 edge19*xh19^3)^2 < rateQ c s edge18 edge19 := by decide +kernel

theorem piece19 : Covered c s ceiling edge18 edge19 := single (direct_cell bounds19)
def edge20 : Q := (3485986881 / 4096000000)
theorem interval20 :
    (edge19 : Q) < (edge20 : Q) := by decide +kernel

def xl20 : Q := (55536663631597 / 70368744177664)
def xh20 : Q := (111073327263195 / 140737488355328)
def yl20 : Q := (145142582977035 / 140737488355328)
def yh20 : Q := (36285645744259 / 35184372088832)
theorem bounds20 :
    Direct c s ceiling edge19 edge20 xl20 xh20 yl20 yh20 := by decide +kernel

def upper20 : Q := (264764412740880278417636622801937337821001336015224612012172779870543987619948892231803364096940799181301193779095839903913209884174533833167080271154076122473097474137142664228670772759535131 / 264897391165203327715083103482587235999614632852382583124422956132069394099048680214157920663640977422586392706095612683400832157640465465312414994626821839850456855708741889007583744896270336)
theorem exactBound20 :
    directQ c (dQ c s edge19 edge20) xl20 xh20 yh20 = upper20 ∧
    upper20 ≤ ceiling := by decide +kernel

theorem grids20 :
    ((xh20 - xl20) : Q) = ((1 / 140737488355328) : Q) ∧
    ((yh20 - yl20) : Q) = ((1 / 140737488355328) : Q) := by decide +kernel

theorem peakBranch20 :
    9/4*(xh20+dQ c s edge19 edge20*xh20^3)^2 < rateQ c s edge19 edge20 := by decide +kernel

theorem piece20 : Covered c s ceiling edge19 edge20 := single (direct_cell bounds20)
def edge21 : Q := (1744936577 / 2048000000)
theorem interval21 :
    (edge20 : Q) < (edge21 : Q) := by decide +kernel

def xl21 : Q := (13889971037339 / 17592186044416)
def xh21 : Q := (111119768298713 / 140737488355328)
def yl21 : Q := (145120321403387 / 140737488355328)
def yh21 : Q := (36280080350847 / 35184372088832)
theorem bounds21 :
    Direct c s ceiling edge20 edge21 xl21 xh21 yl21 yh21 := by decide +kernel

def upper21 : Q := (64775305900057917795090048026056416029627162442814330012935756583866624063568555406198727424554403968995226524592552217658547922123516786181961664370644655848412638057215534696371797 / 64834625501961821728238913819718948419930569238749335053121765996015547537534618067641942328381963634691570945085113993709140037651928942037031378723439543278151546264908428828737536)
theorem exactBound21 :
    directQ c (dQ c s edge20 edge21) xl21 xh21 yh21 = upper21 ∧
    upper21 ≤ ceiling := by decide +kernel

theorem grids21 :
    ((xh21 - xl21) : Q) = ((1 / 140737488355328) : Q) ∧
    ((yh21 - yl21) : Q) = ((1 / 140737488355328) : Q) := by decide +kernel

theorem peakBranch21 :
    9/4*(xh21+dQ c s edge20 edge21*xh21^3)^2 < rateQ c s edge20 edge21 := by decide +kernel

theorem piece21 : Covered c s ceiling edge20 edge21 := single (direct_cell bounds21)
def edge22 : Q := (34976457 / 40960000)
theorem interval22 :
    (edge21 : Q) < (edge22 : Q) := by decide +kernel

def xl22 : Q := (55605745982731 / 70368744177664)
def xh22 : Q := (111211491965463 / 140737488355328)
def yl22 : Q := (36254717053021 / 35184372088832)
def yh22 : Q := (145018868212085 / 140737488355328)
theorem bounds22 :
    Direct c s ceiling edge21 edge22 xl22 xh22 yl22 yh22 := by decide +kernel

def upper22 : Q := (17031104870728914305508964031613066533533617602705282321789804371644600712917531537687659025689429936426768179160604765528044780115367641420193369301270363447842353802792667250362824317125 / 17080357961476155669303586571366304960690457019415797603071994011669257852759559385291007454437396735154289282637487836571380243876285502514427847355710957005160330791214099843590352011264)
theorem exactBound22 :
    directQ c (dQ c s edge21 edge22) xl22 xh22 yh22 = upper22 ∧
    upper22 ≤ ceiling := by decide +kernel

theorem grids22 :
    ((xh22 - xl22) : Q) = ((1 / 140737488355328) : Q) ∧
    ((yh22 - yl22) : Q) = ((1 / 140737488355328) : Q) := by decide +kernel

theorem peakBranch22 :
    9/4*(xh22+dQ c s edge21 edge22*xh22^3)^2 < rateQ c s edge21 edge22 := by decide +kernel

theorem piece22 : Covered c s ceiling edge21 edge22 := single (direct_cell bounds22)
def edge23 : Q := (439148849 / 512000000)
theorem interval23 :
    (edge22 : Q) < (edge23 : Q) := by decide +kernel

def xl23 : Q := (6961894934489 / 8796093022208)
def xh23 : Q := (111390318951825 / 140737488355328)
def yl23 : Q := (72407530029143 / 70368744177664)
def yh23 : Q := (144815060058287 / 140737488355328)
theorem bounds23 :
    Direct c s ceiling edge22 edge23 xl23 xh23 yl23 yh23 := by decide +kernel

def upper23 : Q := (15951657676590502289279159171706076477077682087341873587965487702006985629464459062088495331348037720207277248129371453434946186567518145869410655003279308733013388171064506940427973221 / 16061414147773181229545023152455739056696924358179608986751417924659944045442024462496711412619895142208844955463117435044487172171820552551995119362685727185548470077206811410748669952)
theorem exactBound23 :
    directQ c (dQ c s edge22 edge23) xl23 xh23 yh23 = upper23 ∧
    upper23 ≤ ceiling := by decide +kernel

theorem grids23 :
    ((xh23 - xl23) : Q) = ((1 / 140737488355328) : Q) ∧
    ((yh23 - yl23) : Q) = ((1 / 140737488355328) : Q) := by decide +kernel

theorem peakBranch23 :
    9/4*(xh23+dQ c s edge22 edge23*xh23^3)^2 < rateQ c s edge22 edge23 := by decide +kernel

theorem piece23 : Covered c s ceiling edge22 edge23 := single (direct_cell bounds23)
def edge24 : Q := (221517561 / 256000000)
theorem interval24 :
    (edge23 : Q) < (edge24 : Q) := by decide +kernel

def xl24 : Q := (27932398432221 / 35184372088832)
def xh24 : Q := (111729593728885 / 140737488355328)
def yl24 : Q := (144403924417835 / 140737488355328)
def yh24 : Q := (36100981104459 / 35184372088832)
theorem bounds24 :
    Direct c s ceiling edge23 edge24 xl24 xh24 yl24 yh24 := by decide +kernel

def upper24 : Q := (2173124674433553403607758416365377955429974359344372035214691756821560719039972577700399494633076536722288849158554025495265138033069564019579829397569394285011406952805507070527108869481 / 2205728600875944379202795698741866376124856469124260970528900346762973935641625127655579419011478007083466366889492818697614365985923115549061989974536220956761495604420196190262747201536)
theorem exactBound24 :
    directQ c (dQ c s edge23 edge24) xl24 xh24 yh24 = upper24 ∧
    upper24 ≤ ceiling := by decide +kernel

theorem grids24 :
    ((xh24 - xl24) : Q) = ((1 / 140737488355328) : Q) ∧
    ((yh24 - yl24) : Q) = ((1 / 140737488355328) : Q) := by decide +kernel

theorem peakBranch24 :
    9/4*(xh24+dQ c s edge23 edge24*xh24^3)^2 < rateQ c s edge23 edge24 := by decide +kernel

theorem piece24 : Covered c s ceiling edge23 edge24 := single (direct_cell bounds24)
def edge25 : Q := (112701917 / 128000000)
theorem interval25 :
    (edge24 : Q) < (edge25 : Q) := by decide +kernel

def xl25 : Q := (112335382576355 / 140737488355328)
def xh25 : Q := (28083845644089 / 35184372088832)
def yl25 : Q := (143568234223407 / 140737488355328)
def yh25 : Q := (8973014638963 / 8796093022208)
theorem bounds25 :
    Direct c s ceiling edge24 edge25 xl25 xh25 yl25 yh25 := by decide +kernel

def upper25 : Q := (1125300363852338826729195824977205142687140667949267762435728411384778963244210720194201028824761331090539626848011658649876670967392956716946382417329305996930564229917116868138791953626824569 / 1161123331475356577682971109356846145845031330973999748700734689710650688289737591078431395661657164953101495982951765625924856515136157253652297243559533286785578659237060710486632472544018432)
theorem exactBound25 :
    directQ c (dQ c s edge24 edge25) xl25 xh25 yh25 = upper25 ∧
    upper25 ≤ ceiling := by decide +kernel

theorem grids25 :
    ((xh25 - xl25) : Q) = ((1 / 140737488355328) : Q) ∧
    ((yh25 - yl25) : Q) = ((1 / 140737488355328) : Q) := by decide +kernel

theorem peakBranch25 :
    9/4*(xh25+dQ c s edge24 edge25*xh25^3)^2 < rateQ c s edge24 edge25 := by decide +kernel

theorem piece25 : Covered c s ceiling edge24 edge25 := single (direct_cell bounds25)
def edge26 : Q := (11658819 / 12800000)
theorem interval26 :
    (edge25 : Q) < (edge26 : Q) := by decide +kernel

def xl26 : Q := (28315259680123 / 35184372088832)
def xh26 : Q := (113261038720493 / 140737488355328)
def yl26 : Q := (141847820561917 / 140737488355328)
def yh26 : Q := (70923910280959 / 70368744177664)
theorem bounds26 :
    Direct c s ceiling edge25 edge26 xl26 xh26 yl26 yh26 := by decide +kernel

def upper26 : Q := (4357114592398004808211185853772677415970810128462461967860881801625934326128290708223544842293730054666945618527087875844067893060570869635104612464487415329380966604511070678998783816577 / 4652884360825973960535045642236818013166377089886308086282879019002630039716467586398517301760994328532506424841404692205498576183222157377677487586328297462590829335764538333191886340096)
theorem exactBound26 :
    directQ c (dQ c s edge25 edge26) xl26 xh26 yh26 = upper26 ∧
    upper26 ≤ ceiling := by decide +kernel

theorem grids26 :
    ((xh26 - xl26) : Q) = ((1 / 140737488355328) : Q) ∧
    ((yh26 - yl26) : Q) = ((1 / 140737488355328) : Q) := by decide +kernel

theorem peakBranch26 :
    9/4*(xh26+dQ c s edge25 edge26*xh26^3)^2 < rateQ c s edge25 edge26 := by decide +kernel

theorem piece26 : Covered c s ceiling edge25 edge26 := single (direct_cell bounds26)
def edge27 : Q := (3886273 / 4000000)
theorem interval27 :
    (edge26 : Q) < (edge27 : Q) := by decide +kernel

def xl27 : Q := (113996151964967 / 140737488355328)
def xh27 : Q := (14249518995621 / 17592186044416)
def yl27 : Q := (138239816769011 / 140737488355328)
def yh27 : Q := (34559954192253 / 35184372088832)
theorem bounds27 :
    Direct c s ceiling edge26 edge27 xl27 xh27 yl27 yh27 := by decide +kernel

def upper27 : Q := (137816530892251187499131217833625941370605071233085513275266228604352837451534428276520663172016399676292381574709387200435189324365588012500324388082736725688682697000239974640664084481823904657 / 158500304999442172982465834169629253326622214247338052232416663100388955593395796206808744220083642892701006065566987939349743921811145528158528453689670395572445728571374913602266884520630288384)
theorem exactBound27 :
    directQ c (dQ c s edge26 edge27) xl27 xh27 yh27 = upper27 ∧
    upper27 ≤ ceiling := by decide +kernel

theorem grids27 :
    ((xh27 - xl27) : Q) = ((1 / 140737488355328) : Q) ∧
    ((yh27 - yl27) : Q) = ((1 / 140737488355328) : Q) := by decide +kernel

theorem peakBranch27 :
    9/4*(xh27+dQ c s edge26 edge27*xh27^3)^2 < rateQ c s edge26 edge27 := by decide +kernel

theorem piece27 : Covered c s ceiling edge26 edge27 := single (direct_cell bounds27)
def edge28 : Q := c
theorem interval28 :
    (edge27 : Q) < (edge28 : Q) := by decide +kernel

def xl28 : Q := (113996151964967 / 140737488355328)
def xh28 : Q := (14249518995621 / 17592186044416)
def yl28 : Q := (130774246681347 / 140737488355328)
def yh28 : Q := (32693561670337 / 35184372088832)
theorem bounds28 :
    Direct c s ceiling edge27 edge28 xl28 xh28 yl28 yh28 := by decide +kernel

def upper28 : Q := (117391333641325584124443914282531890937907326517718343911699263965853286023493858087908450879871943627976914660127464812763269884330677006769228328822743496501766782059009756676562359667345757073 / 158500304999442172982465834169629253326622214247338052232416663100388955593395796206808744220083642892701006065566987939349743921811145528158528453689670395572445728571374913602266884520630288384)
theorem exactBound28 :
    directQ c (dQ c s edge27 edge28) xl28 xh28 yh28 = upper28 ∧
    upper28 ≤ ceiling := by decide +kernel

theorem grids28 :
    ((xh28 - xl28) : Q) = ((1 / 140737488355328) : Q) ∧
    ((yh28 - yl28) : Q) = ((1 / 140737488355328) : Q) := by decide +kernel

theorem peakBranch28 :
    9/4*(xh28+dQ c s edge27 edge28*xh28^3)^2 < rateQ c s edge27 edge28 := by decide +kernel

theorem piece28 : Covered c s ceiling edge27 edge28 := single (direct_cell bounds28)
theorem roundedWorst :
    (upper13 : Q) ≤ (upper13 : Q) ∧
    (upper14 : Q) ≤ (upper13 : Q) ∧
    (upper15 : Q) ≤ (upper13 : Q) ∧
    (upper16 : Q) ≤ (upper13 : Q) ∧
    (upper17 : Q) ≤ (upper13 : Q) ∧
    (upper18 : Q) ≤ (upper13 : Q) ∧
    (upper19 : Q) ≤ (upper13 : Q) ∧
    (upper20 : Q) ≤ (upper13 : Q) ∧
    (upper21 : Q) ≤ (upper13 : Q) ∧
    (upper22 : Q) ≤ (upper13 : Q) ∧
    (upper23 : Q) ≤ (upper13 : Q) ∧
    (upper24 : Q) ≤ (upper13 : Q) ∧
    (upper25 : Q) ≤ (upper13 : Q) ∧
    (upper26 : Q) ≤ (upper13 : Q) ∧
    (upper27 : Q) ≤ (upper13 : Q) ∧
    (upper28 : Q) ≤ (upper13 : Q) ∧
    ((ceiling - (1 / (10 ^ 12))) : Q) < (upper13 : Q) ∧
    (upper13 : Q) ≤ (ceiling : Q) ∧
    ((up (upper13 * (10 ^ 12))) : Q) = (999999975174 : Q) := by decide +kernel

theorem fullCover : Covered c s ceiling 0 c := by
  simpa only [edge00, edge28, Rat.cast_zero] using (join (join (join (join piece01 (join piece02 piece03)) (join (join piece04 piece05) (join piece06 piece07))) (join (join piece08 (join piece09 piece10)) (join (join piece11 piece12) (join piece13 piece14)))) (join (join (join piece15 (join piece16 piece17)) (join (join piece18 piece19) (join piece20 piece21))) (join (join piece22 (join piece23 piece24)) (join (join piece25 piece26) (join piece27 piece28)))))
theorem finiteExclusion : Excludes c s ∧ 9*(c:ℝ)*((c:ℝ)^2/2-4*Real.sqrt c/3)/2 < 1 := by
  constructor
  · apply excludes_of_cover _ _ fullCover
    · have h := sqrt_lower (c := 2*c) (s := s) (by decide +kernel) (by decide +kernel)
      simpa only [Rat.cast_mul, Rat.cast_ofNat] using h
    · exact_mod_cast unchangedCutoff.2.2
  · exact one_cutoff (s := cut) (by decide +kernel) (by decide +kernel) unchangedCutoff.1
#print axioms cutBracket
#print axioms sBracket
#print axioms unchangedCutoff
#print axioms interval01
#print axioms area01
#print axioms piece01
#print axioms interval02
#print axioms area02
#print axioms piece02
#print axioms interval03
#print axioms area03
#print axioms piece03
#print axioms interval04
#print axioms area04
#print axioms piece04
#print axioms interval05
#print axioms area05
#print axioms piece05
#print axioms interval06
#print axioms area06
#print axioms piece06
#print axioms interval07
#print axioms area07
#print axioms piece07
#print axioms interval08
#print axioms area08
#print axioms piece08
#print axioms interval09
#print axioms area09
#print axioms piece09
#print axioms interval10
#print axioms area10
#print axioms piece10
#print axioms interval11
#print axioms area11
#print axioms piece11
#print axioms interval12
#print axioms area12
#print axioms piece12
#print axioms interval13
#print axioms bounds13
#print axioms exactBound13
#print axioms grids13
#print axioms peakBranch13
#print axioms piece13
#print axioms interval14
#print axioms bounds14
#print axioms exactBound14
#print axioms grids14
#print axioms peakBranch14
#print axioms piece14
#print axioms interval15
#print axioms bounds15
#print axioms exactBound15
#print axioms grids15
#print axioms peakBranch15
#print axioms piece15
#print axioms interval16
#print axioms bounds16
#print axioms exactBound16
#print axioms grids16
#print axioms peakBranch16
#print axioms piece16
#print axioms interval17
#print axioms bounds17
#print axioms exactBound17
#print axioms grids17
#print axioms peakBranch17
#print axioms piece17
#print axioms interval18
#print axioms bounds18
#print axioms exactBound18
#print axioms grids18
#print axioms peakBranch18
#print axioms piece18
#print axioms interval19
#print axioms bounds19
#print axioms exactBound19
#print axioms grids19
#print axioms peakBranch19
#print axioms piece19
#print axioms interval20
#print axioms bounds20
#print axioms exactBound20
#print axioms grids20
#print axioms peakBranch20
#print axioms piece20
#print axioms interval21
#print axioms bounds21
#print axioms exactBound21
#print axioms grids21
#print axioms peakBranch21
#print axioms piece21
#print axioms interval22
#print axioms bounds22
#print axioms exactBound22
#print axioms grids22
#print axioms peakBranch22
#print axioms piece22
#print axioms interval23
#print axioms bounds23
#print axioms exactBound23
#print axioms grids23
#print axioms peakBranch23
#print axioms piece23
#print axioms interval24
#print axioms bounds24
#print axioms exactBound24
#print axioms grids24
#print axioms peakBranch24
#print axioms piece24
#print axioms interval25
#print axioms bounds25
#print axioms exactBound25
#print axioms grids25
#print axioms peakBranch25
#print axioms piece25
#print axioms interval26
#print axioms bounds26
#print axioms exactBound26
#print axioms grids26
#print axioms peakBranch26
#print axioms piece26
#print axioms interval27
#print axioms bounds27
#print axioms exactBound27
#print axioms grids27
#print axioms peakBranch27
#print axioms piece27
#print axioms interval28
#print axioms bounds28
#print axioms exactBound28
#print axioms grids28
#print axioms peakBranch28
#print axioms piece28
#print axioms roundedWorst
#print axioms fullCover
#print axioms finiteExclusion
end CoverChecker
