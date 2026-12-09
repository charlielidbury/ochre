"""The renaming that turned the temporaries' closure machinery into the quiet one (mc11): `python3 rename.py Temps/X.lean
Temps/Quiet/X.lean` (from Steps/Machine). Applied to Core (its monad part), Attr, Tactic, Moves, EnvLeaves, DecideLeaves,
MachineLeaves, Refs; the patches made after it are listed in `Quiet/Defs.lean`'s module doc."""
import re, sys
def ren(t):
    t = re.sub(r'\bAncEnv\b', 'QAncEnv', t)
    t = re.sub(r'\bAnc\b', 'QAnc', t)
    t = re.sub(r'\bTIn\b', 'QIn', t)
    t = re.sub(r'\bTFrom\b', 'QFrom', t)
    t = re.sub(r'\bTKeeps\b', 'QKeeps', t)
    t = re.sub(r'\bRelBelow\b', 'QBelow', t)
    t = re.sub(r'\btin_', 'qin_', t)
    t = re.sub(r'\btfrom_', 'qfrom_', t)
    t = re.sub(r'\btinGoRestore\b', 'qinGoRestore', t)
    t = re.sub(r'\btinGo\b', 'qinGo', t)
    t = re.sub(r'\btinStep\b', 'qinStep', t)
    t = re.sub(r'\btfromGo\b', 'qfromGo', t)
    t = re.sub(r'\btinConcls\b', 'qinConcls', t)
    t = re.sub(r'\bapplyTinHyp\b', 'applyQinHyp', t)
    t = re.sub(r'\bancHyps\b', 'qancHyps', t)
    t = re.sub(r'\bfillAnc\b', 'fillQAnc', t)
    t = re.sub(r'\bcloseAnc\b', 'closeQAnc', t)
    t = re.sub(r'@\[temps\]', '@[quiet]', t)
    t = re.sub(r'attribute \[temps\]', 'attribute [quiet]', t)
    t = re.sub(r'\btempsLemmas\b', 'quietLemmas', t)
    t = re.sub(r'\btempsExt\b', 'quietExt', t)
    t = re.sub(r'\btempsHead\b', 'quietHead', t)
    t = t.replace('namespace Ochr.Meaning.Steps.Machine\n', 'namespace Ochr.Meaning.Steps.Machine.Quiet\n')
    t = t.replace('end Ochr.Meaning.Steps.Machine\n', 'end Ochr.Meaning.Steps.Machine.Quiet\n')
    t = re.sub(r'import Ochr\.Meaning\.Steps\.Machine\.Temps\.(Defs|Core|Attr|Tactic|Moves|EnvLeaves|DecideLeaves|MachineLeaves|Refs|IH|Hand|Loops)\b', r'import Ochr.Meaning.Steps.Machine.Temps.Quiet.\1', t)
    return t
src = open(sys.argv[1]).read()
open(sys.argv[2], 'w').write(ren(src))
