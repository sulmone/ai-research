# usage: python3 -I nothp.py CMD ARGS...   run CMD with transparent huge pages disabled for it and
# its children (prctl PR_SET_THP_DISABLE, inherited across fork and execve).
import ctypes, os, sys
libc = ctypes.CDLL(None, use_errno=True)
if libc.prctl(41, 1, 0, 0, 0) != 0:
    sys.exit("prctl failed: %d" % ctypes.get_errno())
os.execvp(sys.argv[1], sys.argv[1:])
