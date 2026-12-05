# web/: a public dashboard for a running node

The site's pages, plus two small functions, meant for Vercel. The front page polls
`/api/summary.json` every two seconds; the first function (`api/proxy.js`) fetches it
from your node's HTTP endpoint and lets Vercel's CDN cache it, so any number of
viewers costs the node one request every couple of seconds. The second
(`api/validator.js`) asks mainnet's public RPC about one validator: this project's.
Its addresses are written into that file and into the page, so the validator card
shows this project's validator, not yours, until you change them.

    your node  --metrics 0.0.0.0:9184   <--   api/proxy.js   <--   index.html in browsers

To host your own:

    # on the node (and allow the port through your firewall)
    leansol --identity identity.key --metrics 0.0.0.0:9184

    # here
    vercel link
    echo -n "http://YOUR.NODE.ADDRESS:9184" | vercel env add LEANSOL_ORIGIN production
    vercel deploy --prod

The node's address lives only in that environment variable, not in the repository.

If the Vercel project is connected to the GitHub repository, set its Root Directory to `web` (Project
Settings → Build and Deployment), so that every push builds this site rather than the repository's root.
