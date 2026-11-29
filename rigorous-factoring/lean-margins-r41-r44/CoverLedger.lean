import Model
open Model

open Ledger
namespace CoverLedger
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def c : Q := (3886273 / 2000000)
def ceiling : Q := (999999975187 / 1000000000000)
def cut : Q := (696982155438717 / 500000000000000)
theorem cutBracket :
    (0 : Q) < (cut : Q) ∧
    ((cut ^ 2) : Q) ≤ ((3886273 / 2000000) : Q) ∧
    ((3886273 / 2000000) : Q) < (((cut + (1 / 1000000000000000)) ^ 2) : Q) := by decide +kernel

def s : Q := (492840808476733 / 250000000000000)
theorem sBracket :
    (0 : Q) < (s : Q) ∧
    ((s ^ 2) : Q) ≤ ((3886273 / 1000000) : Q) ∧
    ((3886273 / 1000000) : Q) < (((s + (1 / 1000000000000000)) ^ 2) : Q) := by decide +kernel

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

def xl13 : Q := (108446993793 / 137438953472)
def xh13 : Q := (54223496897 / 68719476736)
def yl13 : Q := (35441510603 / 34359738368)
def yh13 : Q := (141766042413 / 137438953472)
theorem bounds13 :
    Direct c s ceiling edge12 edge13 xl13 xh13 yl13 yh13 := by decide +kernel

def upper13 : Q := (10135959164173915746486286473943587590799520288300066020719619646020995955569900036153790538061623627087281938132179809064646411390847812928168454707281005117185044216710682191 / 10135959415683940689938988766564225159872595057751738630295253570936631977198622968476607425217016867761568110433094727547457505330190258768845146456422042903979753950351982592)
theorem exactBound13 :
    directQ c (dQ c s edge12 edge13) xl13 xh13 yh13 = upper13 ∧
    upper13 ≤ ceiling := by decide +kernel

theorem grids13 :
    ((xh13 - xl13) : Q) = ((1 / 137438953472) : Q) ∧
    ((yh13 - yl13) : Q) = ((1 / 137438953472) : Q) := by decide +kernel

theorem peakBranch13 :
    9/4*(xh13+dQ c s edge12 edge13*xh13^3)^2 < rateQ c s edge12 edge13 := by decide +kernel

theorem piece13 : Covered c s ceiling edge12 edge13 := single (direct_cell bounds13)
def edge14 : Q := (3567641363003 / 4194304000000)
theorem interval14 :
    (edge13 : Q) < (edge14 : Q) := by decide +kernel

def xl14 : Q := (54223502479 / 68719476736)
def xh14 : Q := (108447004959 / 137438953472)
def yl14 : Q := (70883015181 / 68719476736)
def yh14 : Q := (141766030363 / 137438953472)
theorem bounds14 :
    Direct c s ceiling edge13 edge14 xl14 xh14 yl14 yh14 := by decide +kernel

def upper14 : Q := (109419403280288683266553541874831494579929253851268156901931013328929456519730599962602266643923567584454793790424453627553658771301859736956039965968450149164030364805136575057 / 109419432211089538645091976834990566224359773741723008918809065007576006608417968500569183834853344476447565370619474729517515806092270073831935955756373791189162660715491753984)
theorem exactBound14 :
    directQ c (dQ c s edge13 edge14) xl14 xh14 yh14 = upper14 ∧
    upper14 ≤ ceiling := by decide +kernel

theorem grids14 :
    ((xh14 - xl14) : Q) = ((1 / 137438953472) : Q) ∧
    ((yh14 - yl14) : Q) = ((1 / 137438953472) : Q) := by decide +kernel

theorem peakBranch14 :
    9/4*(xh14+dQ c s edge13 edge14*xh14^3)^2 < rateQ c s edge13 edge14 := by decide +kernel

theorem piece14 : Covered c s ceiling edge13 edge14 := single (direct_cell bounds14)
def edge15 : Q := (891911312319 / 1048576000000)
theorem interval15 :
    (edge14 : Q) < (edge15 : Q) := by decide +kernel

def xl15 : Q := (54223524809 / 68719476736)
def xh15 : Q := (108447049619 / 137438953472)
def yl15 : Q := (35441502299 / 34359738368)
def yh15 : Q := (141766009197 / 137438953472)
theorem bounds15 :
    Direct c s ceiling edge14 edge15 xl15 xh15 yl15 yh15 := by decide +kernel

def upper15 : Q := (26713776774243381105628869723562395083337390201305475594476349358931464769130117115797269068649266022021798655662016366850647282885465181739418895520371346651918577184577903 / 26713794573889111926423259107853200639670433370055613645257999371962153013106763458465970032899973888984649058965713440890621077486243305641761682703509150839998909832495104)
theorem exactBound15 :
    directQ c (dQ c s edge14 edge15) xl15 xh15 yh15 = upper15 ∧
    upper15 ≤ ceiling := by decide +kernel

theorem grids15 :
    ((xh15 - xl15) : Q) = ((1 / 137438953472) : Q) ∧
    ((yh15 - yl15) : Q) = ((1 / 137438953472) : Q) := by decide +kernel

theorem peakBranch15 :
    9/4*(xh15+dQ c s edge14 edge15*xh15^3)^2 < rateQ c s edge14 edge15 := by decide +kernel

theorem piece15 : Covered c s ceiling edge14 edge15 := single (direct_cell bounds15)
def edge16 : Q := (6968087489 / 8192000000)
theorem interval16 :
    (edge15 : Q) < (edge16 : Q) := by decide +kernel

def xl16 : Q := (108447228255 / 137438953472)
def xh16 : Q := (3388975883 / 4294967296)
def yl16 : Q := (70882962267 / 68719476736)
def yh16 : Q := (141765924535 / 137438953472)
theorem bounds16 :
    Direct c s ceiling edge15 edge16 xl16 xh16 yl16 yh16 := by decide +kernel

def upper16 : Q := (23745775868338065048397584335585957708773118633428311953059036948197512160707247334176146708262753377362071299504883603128629595090165342052275735581212363154105780797675125 / 23745829863853519607582407515340413808462082643708116846893932408723109968702581401113873518650997306177847647262819522033031235636934981766019484688001745083580484207771648)
theorem exactBound16 :
    directQ c (dQ c s edge15 edge16) xl16 xh16 yh16 = upper16 ∧
    upper16 ≤ ceiling := by decide +kernel

theorem grids16 :
    ((xh16 - xl16) : Q) = ((1 / 137438953472) : Q) ∧
    ((yh16 - yl16) : Q) = ((1 / 137438953472) : Q) := by decide +kernel

theorem peakBranch16 :
    9/4*(xh16+dQ c s edge15 edge16*xh16^3)^2 < rateQ c s edge15 edge16 := by decide +kernel

theorem piece16 : Covered c s ceiling edge15 edge16 := single (direct_cell bounds16)
def edge17 : Q := (11149717237 / 13107200000)
theorem interval17 :
    (edge16 : Q) < (edge17 : Q) := by decide +kernel

def xl17 : Q := (108450085659 / 137438953472)
def xh17 : Q := (27112521415 / 34359738368)
def yl17 : Q := (35441466875 / 34359738368)
def yh17 : Q := (141765867501 / 137438953472)
theorem bounds17 :
    Direct c s ceiling edge16 edge17 xl17 xh17 yl17 yh17 := by decide +kernel

def upper17 : Q := (23749553506071555258101617667972795353524715790965575066662700962633155197241999263839821000617015209035125489638706871303697830336188696939426500977237520232203620123438057 / 23749584089215127137786107005016235547954759360877751663208506325694008880631391092913762360964361025523359470221649795784760350718246378277722278673431147982579401016475648)
theorem exactBound17 :
    directQ c (dQ c s edge16 edge17) xl17 xh17 yh17 = upper17 ∧
    upper17 ≤ ceiling := by decide +kernel

theorem grids17 :
    ((xh17 - xl17) : Q) = ((1 / 137438953472) : Q) ∧
    ((yh17 - yl17) : Q) = ((1 / 137438953472) : Q) := by decide +kernel

theorem peakBranch17 :
    9/4*(xh17+dQ c s edge16 edge17*xh17^3)^2 < rateQ c s edge16 edge17 := by decide +kernel

theorem piece17 : Covered c s ceiling edge16 edge17 := single (direct_cell bounds17)
def edge18 : Q := (27876236229 / 32768000000)
theorem interval18 :
    (edge17 : Q) < (edge18 : Q) := by decide +kernel

def xl18 : Q := (54226470793 / 68719476736)
def xh18 : Q := (108452941587 / 137438953472)
def yl18 : Q := (141759321657 / 137438953472)
def yh18 : Q := (70879660829 / 68719476736)
theorem bounds18 :
    Direct c s ceiling edge17 edge18 xl18 xh18 yl18 yh18 := by decide +kernel

def upper18 : Q := (313661332783762425726007931529761322774117551482256975542196791202200428925482777416817262047563627011587741061919445537727881276856853015945690105766696322384514882873 / 313703324308015822932606070716100008341244186338438086510495442019389837355103221898165341950973983615202224572913741811484728042082275847934246899713450961735312736256)
theorem exactBound18 :
    directQ c (dQ c s edge17 edge18) xl18 xh18 yh18 = upper18 ∧
    upper18 ≤ ceiling := by decide +kernel

theorem grids18 :
    ((xh18 - xl18) : Q) = ((1 / 137438953472) : Q) ∧
    ((yh18 - yl18) : Q) = ((1 / 137438953472) : Q) := by decide +kernel

theorem peakBranch18 :
    9/4*(xh18+dQ c s edge17 edge18*xh18^3)^2 < rateQ c s edge17 edge18 := by decide +kernel

theorem piece18 : Covered c s ceiling edge17 edge18 := single (direct_cell bounds18)
def edge19 : Q := (13940061251 / 16384000000)
theorem interval19 :
    (edge18 : Q) < (edge19 : Q) := by decide +kernel

def xl19 : Q := (27114662253 / 34359738368)
def xh19 : Q := (108458649013 / 137438953472)
def yl19 : Q := (141753150171 / 137438953472)
def yh19 : Q := (35438287543 / 34359738368)
theorem bounds19 :
    Direct c s ceiling edge18 edge19 xl19 xh19 yl19 yh19 := by decide +kernel

def upper19 : Q := (90617149889722447190053615145176583651361220069036192077015278666881938173128301814093193347503111404820105510264500591583134607031036651091996821994425587161812876719 / 90640404093999820352379542961816233243887038088203838227868438547948917248172204630827811382655269136084388369938298536667331847229227332946759851957165920228256776192)
theorem exactBound19 :
    directQ c (dQ c s edge18 edge19) xl19 xh19 yh19 = upper19 ∧
    upper19 ≤ ceiling := by decide +kernel

theorem grids19 :
    ((xh19 - xl19) : Q) = ((1 / 137438953472) : Q) ∧
    ((yh19 - yl19) : Q) = ((1 / 137438953472) : Q) := by decide +kernel

theorem peakBranch19 :
    9/4*(xh19+dQ c s edge18 edge19*xh19^3)^2 < rateQ c s edge18 edge19 := by decide +kernel

theorem piece19 : Covered c s ceiling edge18 edge19 := single (direct_cell bounds19)
def edge20 : Q := (3485986881 / 4096000000)
theorem interval20 :
    (edge19 : Q) < (edge20 : Q) := by decide +kernel

def xl20 : Q := (108470046155 / 137438953472)
def xh20 : Q := (27117511539 / 34359738368)
def yl20 : Q := (17717600461 / 17179869184)
def yh20 : Q := (141740803689 / 137438953472)
theorem bounds20 :
    Direct c s ceiling edge19 edge20 xl20 xh20 yl20 yh20 := by decide +kernel

def upper20 : Q := (213874989370948927946742885904903052789340310233334703382588973289509044278166472600878454142758074290070710277335696882995881753515920399626063852456594091322004050794818497 / 213982408484113734499158822016138639919464834236932370353660129756372973170156711736455695437108993150593189521042357734542000904910467418407205199262403358192610935499128832)
theorem exactBound20 :
    directQ c (dQ c s edge19 edge20) xl20 xh20 yh20 = upper20 ∧
    upper20 ≤ ceiling := by decide +kernel

theorem grids20 :
    ((xh20 - xl20) : Q) = ((1 / 137438953472) : Q) ∧
    ((yh20 - yl20) : Q) = ((1 / 137438953472) : Q) := by decide +kernel

theorem peakBranch20 :
    9/4*(xh20+dQ c s edge19 edge20*xh20^3)^2 < rateQ c s edge19 edge20 := by decide +kernel

theorem piece20 : Covered c s ceiling edge19 edge20 := single (direct_cell bounds20)
def edge21 : Q := (1744936577 / 2048000000)
theorem interval21 :
    (edge20 : Q) < (edge21 : Q) := by decide +kernel

def xl21 : Q := (108515398729 / 137438953472)
def xh21 : Q := (54257699365 / 68719476736)
def yl21 : Q := (70859531935 / 68719476736)
def yh21 : Q := (141719063871 / 137438953472)
theorem bounds21 :
    Direct c s ceiling edge20 edge21 xl21 xh21 yl21 yh21 := by decide +kernel

def upper21 : Q := (214323508853500227332420880796119460419205590684804655649419895038085423402720797186715494165859192521117416112834116510454577570792215107353457066127978500228345878614854043 / 214519780949436297495947212549976714764967550676717868821055652415874011142823874608170883877015847137772135302991947219683639982194152275688576996318945997377676358642040832)
theorem exactBound21 :
    directQ c (dQ c s edge20 edge21) xl21 xh21 yh21 = upper21 ∧
    upper21 ≤ ceiling := by decide +kernel

theorem grids21 :
    ((xh21 - xl21) : Q) = ((1 / 137438953472) : Q) ∧
    ((yh21 - yl21) : Q) = ((1 / 137438953472) : Q) := by decide +kernel

theorem peakBranch21 :
    9/4*(xh21+dQ c s edge20 edge21*xh21^3)^2 < rateQ c s edge20 edge21 := by decide +kernel

theorem piece21 : Covered c s ceiling edge20 edge21 := single (direct_cell bounds21)
def edge22 : Q := (34976457 / 40960000)
theorem interval22 :
    (edge21 : Q) < (edge22 : Q) := by decide +kernel

def xl22 : Q := (54302486311 / 68719476736)
def xh22 : Q := (108604972623 / 137438953472)
def yl22 : Q := (17702498561 / 17179869184)
def yh22 : Q := (141619988489 / 137438953472)
theorem bounds22 :
    Direct c s ceiling edge21 edge22 xl22 xh22 yl22 yh22 := by decide +kernel

def upper22 : Q := (419849150169943499956101970961870959839484305877743730859995857951161924514360201479320468200965006271790150280633376712973924860208287692284799273154477215642063643843381 / 421063332593407265260769509331232559741410326849987227619119051532337571106166101370726684466178497320684242266808727706449018539734750948526716063394438500907862233972736)
theorem exactBound22 :
    directQ c (dQ c s edge21 edge22) xl22 xh22 yh22 = upper22 ∧
    upper22 ≤ ceiling := by decide +kernel

theorem grids22 :
    ((xh22 - xl22) : Q) = ((1 / 137438953472) : Q) ∧
    ((yh22 - yl22) : Q) = ((1 / 137438953472) : Q) := by decide +kernel

theorem peakBranch22 :
    9/4*(xh22+dQ c s edge21 edge22*xh22^3)^2 < rateQ c s edge21 edge22 := by decide +kernel

theorem piece22 : Covered c s ceiling edge21 edge22 := single (direct_cell bounds22)
def edge23 : Q := (439148849 / 512000000)
theorem interval23 :
    (edge22 : Q) < (edge23 : Q) := by decide +kernel

def xl23 : Q := (108779608351 / 137438953472)
def xh23 : Q := (3399362761 / 4294967296)
def yl23 : Q := (4419404909 / 4294967296)
def yh23 : Q := (141420957089 / 137438953472)
theorem bounds23 :
    Direct c s ceiling edge22 edge23 xl23 xh23 yl23 yh23 := by decide +kernel

def upper23 : Q := (216185273850408752710337796918776008939317990106541038874557605599537055457241958070804513605042935542116907510658905633469602292128782249112416834690467425054253442724981597 / 217672751402564334785080505879840433568489173815741232042108157934790321036560084203459060237815647512821893310681776368861424135642192198706625543287453969909791337146744832)
theorem exactBound23 :
    directQ c (dQ c s edge22 edge23) xl23 xh23 yh23 = upper23 ∧
    upper23 ≤ ceiling := by decide +kernel

theorem grids23 :
    ((xh23 - xl23) : Q) = ((1 / 137438953472) : Q) ∧
    ((yh23 - yl23) : Q) = ((1 / 137438953472) : Q) := by decide +kernel

theorem peakBranch23 :
    9/4*(xh23+dQ c s edge22 edge23*xh23^3)^2 < rateQ c s edge22 edge23 := by decide +kernel

theorem piece23 : Covered c s ceiling edge22 edge23 := single (direct_cell bounds23)
def edge24 : Q := (221517561 / 256000000)
theorem interval24 :
    (edge23 : Q) < (edge24 : Q) := by decide +kernel

def xl24 : Q := (109110931375 / 137438953472)
def xh24 : Q := (6819433211 / 8589934592)
def yl24 : Q := (141019457439 / 137438953472)
def yh24 : Q := (4406858045 / 4294967296)
theorem bounds24 :
    Direct c s ceiling edge23 edge24 xl24 xh24 yl24 yh24 := by decide +kernel

def upper24 : Q := (218404341824881640176320895974858497611319762202848178727763358950595050317847878340976591992554895806922746832058003591693009794583613419476017546190362912178711630265770125 / 221681116126593602612804427828528417308008292784108002633266360511594594644955828954288675607082216246732745220832325353023535900350551406057413004727478635302480180078968832)
theorem exactBound24 :
    directQ c (dQ c s edge23 edge24) xl24 xh24 yh24 = upper24 ∧
    upper24 ≤ ceiling := by decide +kernel

theorem grids24 :
    ((xh24 - xl24) : Q) = ((1 / 137438953472) : Q) ∧
    ((yh24 - yl24) : Q) = ((1 / 137438953472) : Q) := by decide +kernel

theorem peakBranch24 :
    9/4*(xh24+dQ c s edge23 edge24*xh24^3)^2 < rateQ c s edge23 edge24 := by decide +kernel

theorem piece24 : Covered c s ceiling edge23 edge24 := single (direct_cell bounds24)
def edge25 : Q := (112701917 / 128000000)
theorem interval25 :
    (edge24 : Q) < (edge25 : Q) := by decide +kernel

def xl25 : Q := (109702522047 / 137438953472)
def xh25 : Q := (1714101907 / 2147483648)
def yl25 : Q := (140203353733 / 137438953472)
def yh25 : Q := (70101676867 / 68719476736)
theorem bounds25 :
    Direct c s ceiling edge24 edge25 xl25 xh25 yl25 yh25 := by decide +kernel

def upper25 : Q := (24658485102210347374804958030008569486524031979030856987382676563961584357221518794936493685854886966660883539698490672149147729258875384429287067134622588219807529056661653 / 25443466731691365744521474479683657744826898353028446793065152782936797224904625218108944175686399421532786613148006299146064214304331142876421699371260338328987441874075648)
theorem exactBound25 :
    directQ c (dQ c s edge24 edge25) xl25 xh25 yh25 = upper25 ∧
    upper25 ≤ ceiling := by decide +kernel

theorem grids25 :
    ((xh25 - xl25) : Q) = ((1 / 137438953472) : Q) ∧
    ((yh25 - yl25) : Q) = ((1 / 137438953472) : Q) := by decide +kernel

theorem peakBranch25 :
    9/4*(xh25+dQ c s edge24 edge25*xh25^3)^2 < rateQ c s edge24 edge25 := by decide +kernel

theorem piece25 : Covered c s ceiling edge24 edge25 := single (direct_cell bounds25)
def edge26 : Q := (11658819 / 12800000)
theorem interval26 :
    (edge25 : Q) < (edge26 : Q) := by decide +kernel

def xl26 : Q := (110606483125 / 137438953472)
def xh26 : Q := (55303241563 / 68719476736)
def yl26 : Q := (138523262267 / 137438953472)
def yh26 : Q := (34630815567 / 34359738368)
theorem bounds26 :
    Direct c s ceiling edge25 edge26 xl26 xh26 yl26 yh26 := by decide +kernel

def upper26 : Q := (225257544846806377616531941904574535768155637469108189916980969872641043634267035611426436550027407026858125506556787856337163737747326451650696315597821500962082528219936191 / 240548483482902613845178364962422599411823771118021497562451020749980844312445250736124667866669753863901693869496895805212160920706618481927044102964369288171190722423160832)
theorem exactBound26 :
    directQ c (dQ c s edge25 edge26) xl26 xh26 yh26 = upper26 ∧
    upper26 ≤ ceiling := by decide +kernel

theorem grids26 :
    ((xh26 - xl26) : Q) = ((1 / 137438953472) : Q) ∧
    ((yh26 - yl26) : Q) = ((1 / 137438953472) : Q) := by decide +kernel

theorem peakBranch26 :
    9/4*(xh26+dQ c s edge25 edge26*xh26^3)^2 < rateQ c s edge25 edge26 := by decide +kernel

theorem piece26 : Covered c s ceiling edge25 edge26 := single (direct_cell bounds26)
def edge27 : Q := (3886273 / 4000000)
theorem interval27 :
    (edge26 : Q) < (edge27 : Q) := by decide +kernel

def xl27 : Q := (111324367153 / 137438953472)
def xh27 : Q := (55662183577 / 68719476736)
def yl27 : Q := (134999821063 / 137438953472)
def yh27 : Q := (16874977633 / 17179869184)
theorem bounds27 :
    Direct c s ceiling edge26 edge27 xl27 xh27 yl27 yh27 := by decide +kernel

def upper27 : Q := (217436146631038352676566641877198273561254225403210233405659204904362136596435952564268605672721450980567203389904187000351932037063198734225529577440028479283288417780137747 / 250069388159333474964054466341826418505099716781495640447654167612180571711827466724999172143041429705805991674887996535447655284583712501727732640599178328912419210324344832)
theorem exactBound27 :
    directQ c (dQ c s edge26 edge27) xl27 xh27 yh27 = upper27 ∧
    upper27 ≤ ceiling := by decide +kernel

theorem grids27 :
    ((xh27 - xl27) : Q) = ((1 / 137438953472) : Q) ∧
    ((yh27 - yl27) : Q) = ((1 / 137438953472) : Q) := by decide +kernel

theorem peakBranch27 :
    9/4*(xh27+dQ c s edge26 edge27*xh27^3)^2 < rateQ c s edge26 edge27 := by decide +kernel

theorem piece27 : Covered c s ceiling edge26 edge27 := single (direct_cell bounds27)
def edge28 : Q := c
theorem interval28 :
    (edge27 : Q) < (edge28 : Q) := by decide +kernel

def xl28 : Q := (111324367153 / 137438953472)
def xh28 : Q := (55662183577 / 68719476736)
def yl28 : Q := (63854612637 / 68719476736)
def yh28 : Q := (127709225275 / 137438953472)
theorem bounds28 :
    Direct c s ceiling edge27 edge28 xl28 xh28 yl28 yh28 := by decide +kernel

def upper28 : Q := (185210867444311920322706320478578365366417607261924404040150829989165595528561358967436835168285408926921721619042991366469392882146706586367176052302227124662029525496921875 / 250069388159333474964054466341826418505099716781495640447654167612180571711827466724999172143041429705805991674887996535447655284583712501727732640599178328912419210324344832)
theorem exactBound28 :
    directQ c (dQ c s edge27 edge28) xl28 xh28 yh28 = upper28 ∧
    upper28 ≤ ceiling := by decide +kernel

theorem grids28 :
    ((xh28 - xl28) : Q) = ((1 / 137438953472) : Q) ∧
    ((yh28 - yl28) : Q) = ((1 / 137438953472) : Q) := by decide +kernel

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
    ((up (upper13 * (10 ^ 12))) : Q) = (999999975187 : Q) := by decide +kernel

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
end CoverLedger
