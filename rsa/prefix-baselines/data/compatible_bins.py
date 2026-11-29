import numpy as np

def best_compatible_bins(s):
    """For ten-bit prefixes choose a compatible pair with maximal continuous hit mass."""
    # Coordinates are the 34-bit factors divided by 2**33. Only product magnitude is used.
    values = np.asarray(s,dtype=float)[:,None]
    root = np.sqrt(values)
    digits = np.arange(512,1024)[None,:]
    left = np.maximum(root, digits / 512)
    right = (digits+1) / 512
    # The derivative of s/u on the ordered interval is at most 1 in absolute value.
    # Thus each active larger-prefix bin overlaps at most two smaller-prefix bins.
    js_low = np.clip(np.floor(512*values/right),512,1023).astype(int)
    js_high = np.clip(np.floor(512*values/left),512,1023).astype(int)
    score = []
    for js in (js_low, js_high):
        q_left = np.maximum(root,512*values/(js+1))
        q_right = np.minimum(2,512*values/js)
        feasible = np.minimum(right,q_right) > np.maximum(left,q_left)
        # Conditional density is proportional to 1/u, so maximizing the endpoint
        # ratio maximizes the log mass of the union, which is a single interval.
        ratio = np.maximum(right,q_right)/np.minimum(left,q_left)
        score.append(np.where(feasible,ratio,0.))
    scores = np.stack(score,axis=1)
    n = scores.shape[0]
    chosen = scores.reshape(n,-1).argmax(axis=1)
    case, index = chosen//512, chosen%512
    assert np.all(scores[np.arange(n),case,index] > 1)
    q_index = np.where(case==0,js_low[np.arange(n),index],js_high[np.arange(n),index])
    return index+512,q_index
